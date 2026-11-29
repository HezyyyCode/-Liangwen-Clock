// 梁文谷时钟 —— Windows 桌面悬浮时钟
// 特性：无边框 / 可拖动 / 可缩放 / 逐像素透明 / 总在最前 / 北京时间 / 峰谷状态 / 点击看价
#define WIN32_LEAN_AND_MEAN
#define NOMINMAX
#include <windows.h>
#include <windowsx.h>
#include <objidl.h>
#include <propidl.h>
#include <gdiplus.h>
#include <string>
#include <vector>
#include <cstdint>
#include <cmath>
#include <memory>
#include <algorithm>
#include <cstdio>

using namespace Gdiplus;


// ---------------------------------------------------------------- 常量 / 全局

static HINSTANCE        g_inst        = nullptr;
static HWND             g_main        = nullptr;
static HWND             g_price       = nullptr;
static ULONG_PTR        g_token       = 0;
static bool             g_card        = true;   // 背景卡片
static bool             g_topmost     = true;    // 总在最前
static bool             g_hover       = false;   // 鼠标悬停在状态文字上
static RECT             g_statusRect  = {0, 0, 0, 0};
static bool             g_priceShown  = false;
static DWORD            g_priceShownAt = 0;
static bool             g_inRender    = false;
static int              g_canvasW     = 0, g_canvasH = 0;
static std::wstring     g_iniPath;
static std::wstring     ExeDir();
static int              g_lastSec     = -1;
static bool             g_dirty       = true;
static FontFamily*      g_fam         = nullptr;
static Graphics*        g_mg          = nullptr;
static std::unique_ptr<Bitmap> g_measureBmp;

static const int64_t BJ_OFFSET = 8LL * 3600;          // 北京时间固定 UTC+8
static const int64_t UNIX_EPOCH_OFFSET = 11644473600LL;

static const Color C_TEXT(255, 240, 244, 250);
static const Color C_MID (238, 224, 231, 242);
static const Color C_DIM (215, 180, 191, 206);
static const Color C_GU  (255,  66, 214, 170);        // 梁文谷：青绿
static const Color C_FENG(255, 255, 140,  74);        // 梁文峰：橙
static const Color C_CARD_BG (150, 10, 12, 16);
static const Color C_CARD_LINE(70, 255, 255, 255);

static const wchar_t* kWeek[7] = { L"周日", L"周一", L"周二", L"周三", L"周四", L"周五", L"周六" };

static const wchar_t* kAboutText =
    L"梁文时钟1.0 —— Hezyyy 制作\n使用MIT开源协议发布，欢迎各位使用、修改\n"
    L"· 拖动移动位置，拖边框缩放\n"
    L"· 点击「梁文峰 / 梁文谷」状态文字查看价目\n"
    L"· 右键更多设置\n\n"
    L"时钟跟随 Windows 系统时区；峰谷计价按北京时间（UTC+8）计算。\n"
    L"高峰：工作日 09:00–12:00、14:00–18:00（法定节假日除外）\n"
    L"其余时段与周末为低谷，价格为高峰的一半。";

struct Seg { std::wstring t; Color c; };

// ---------------------------------------------------------------- 分层画布

struct Canvas {
    HDC     dc     = nullptr;
    HBITMAP bmp    = nullptr;
    HGDIOBJ oldBmp = nullptr;
    void*   bits   = nullptr;
    int     w      = 0, h = 0;

    ~Canvas() { Destroy(); }

    void Destroy() {
        if (dc) {
            if (oldBmp) SelectObject(dc, oldBmp);
            if (bmp)    DeleteObject(bmp);
            DeleteDC(dc);
        }
        dc = nullptr; bmp = nullptr; oldBmp = nullptr; bits = nullptr; w = h = 0;
    }

    bool Ensure(int nw, int nh) {
        if (nw <= 0 || nh <= 0) return false;
        if (dc && nw == w && nh == h) return true;
        Destroy();
        dc = CreateCompatibleDC(nullptr);
        if (!dc) return false;
        BITMAPINFO bi{};
        bi.bmiHeader.biSize        = sizeof(BITMAPINFOHEADER);
        bi.bmiHeader.biWidth       = nw;
        bi.bmiHeader.biHeight      = -nh;      // top-down
        bi.bmiHeader.biPlanes      = 1;
        bi.bmiHeader.biBitCount    = 32;
        bi.bmiHeader.biCompression = BI_RGB;
        void* p = nullptr;
        bmp = CreateDIBSection(dc, &bi, DIB_RGB_COLORS, &p, nullptr, 0);
        if (!bmp) { Destroy(); return false; }
        oldBmp = SelectObject(dc, bmp);
        bits = p; w = nw; h = nh;
        return true;
    }

    void Push(HWND hwnd) {
        RECT wr{};
        GetWindowRect(hwnd, &wr);
        POINT src{ 0, 0 };
        SIZE  sz{ w, h };
        POINT dst{ wr.left, wr.top };
        BLENDFUNCTION bf{ AC_SRC_OVER, 0, 255, AC_SRC_ALPHA };
        UpdateLayeredWindow(hwnd, nullptr, &dst, &sz, dc, &src, 0, &bf, ULW_ALPHA);
    }
};

static Canvas g_cv, g_pcv;

// ---------------------------------------------------------------- 时间 / 峰谷

static int64_t NowSec() {                       // 当前时间（UTC 纪元秒）
    FILETIME ft{};
    GetSystemTimeAsFileTime(&ft);
    uint64_t t = ((uint64_t)ft.dwHighDateTime << 32) | ft.dwLowDateTime;
    return (int64_t)(t / 10000000ULL) - UNIX_EPOCH_OFFSET;
}

static SYSTEMTIME FromSec(int64_t sec) {        // 纪元秒 -> 该秒对应的 UTC 墙上时间
    uint64_t t = (uint64_t)(sec + UNIX_EPOCH_OFFSET) * 10000000ULL;
    FILETIME ft{ (DWORD)t, (DWORD)(t >> 32) };
    SYSTEMTIME st{};
    FileTimeToSystemTime(&ft, &st);
    return st;
}

static int64_t ToFiletime100ns(const SYSTEMTIME& st) {
    FILETIME ft{};
    if (!SystemTimeToFileTime(&st, &ft)) return 0;
    return (int64_t)((((uint64_t)ft.dwHighDateTime) << 32) | ft.dwLowDateTime);
}

// 系统本地时间（跟随 Windows 时区设置，含夏令时）
static SYSTEMTIME LocalNow() {
    SYSTEMTIME st{};
    GetLocalTime(&st);
    return st;
}

// 本地时区相对 UTC 的偏移（分钟），如北京 = 480
static int LocalOffsetMinutes() {
    SYSTEMTIME utc{}, loc{};
    GetSystemTime(&utc);
    if (!SystemTimeToTzSpecificLocalTime(nullptr, &utc, &loc)) return 0;
    return (int)((ToFiletime100ns(loc) - ToFiletime100ns(utc)) / 600000000LL);
}

// 北京时间（UTC+8，无夏令时）
static SYSTEMTIME BeijingNow(int64_t utcSec) { return FromSec(utcSec + BJ_OFFSET); }

// 中国法定节假日（2026，国办发明电〔2025〕7 号）。可在 exe 同目录 holidays.txt 增补。
struct DayKey { int y, m, d; };
static std::vector<DayKey> g_holidays;

static void AddHolRange(int y, int m, int d, int days) {
    // 用 FILETIME 递推，跨月安全
    SYSTEMTIME st{};
    st.wYear = (WORD)y; st.wMonth = (WORD)m; st.wDay = (WORD)d;
    FILETIME ft{};
    if (!SystemTimeToFileTime(&st, &ft)) return;
    uint64_t t = ((uint64_t)ft.dwHighDateTime << 32) | ft.dwLowDateTime;
    for (int i = 0; i < days; ++i) {
        uint64_t cur = t + (uint64_t)i * 864000000000ULL;
        FILETIME f2{ (DWORD)cur, (DWORD)(cur >> 32) };
        SYSTEMTIME s2{};
        if (FileTimeToSystemTime(&f2, &s2))
            g_holidays.push_back({ s2.wYear, s2.wMonth, s2.wDay });
    }
}

static void LoadHolidays(const std::wstring& dir) {
    // 2026 年官方安排
    AddHolRange(2026, 1, 1, 3);     // 元旦
    AddHolRange(2026, 2, 15, 9);    // 春节
    AddHolRange(2026, 4, 4, 3);     // 清明
    AddHolRange(2026, 5, 1, 5);     // 劳动节
    AddHolRange(2026, 6, 19, 3);    // 端午
    AddHolRange(2026, 9, 25, 3);    // 中秋
    AddHolRange(2026, 10, 1, 7);    // 国庆

    // 可选的用户补充：holidays.txt，每行 YYYY-MM-DD 或 YYYY-MM-DD~YYYY-MM-DD
    std::wstring path = dir + L"\\holidays.txt";
    HANDLE h = CreateFileW(path.c_str(), GENERIC_READ, FILE_SHARE_READ, nullptr,
                           OPEN_EXISTING, FILE_ATTRIBUTE_NORMAL, nullptr);
    if (h == INVALID_HANDLE_VALUE) return;
    std::string raw;
    char buf[4096];
    DWORD got = 0;
    while (ReadFile(h, buf, sizeof(buf), &got, nullptr) && got > 0) raw.append(buf, got);
    CloseHandle(h);

    int len = MultiByteToWideChar(CP_UTF8, 0, raw.c_str(), (int)raw.size(), nullptr, 0);
    std::wstring text((size_t)len, L'\0');
    if (len > 0) MultiByteToWideChar(CP_UTF8, 0, raw.c_str(), (int)raw.size(), &text[0], len);

    size_t pos = 0;
    while (pos <= text.size()) {
        size_t e = text.find(L'\n', pos);
        if (e == std::wstring::npos) e = text.size();
        std::wstring line = text.substr(pos, e - pos);
        pos = e + 1;
        while (!line.empty() && (line.back() == L'\r' || line.back() == L' ' || line.back() == L'\t')) line.pop_back();
        while (!line.empty() && (line.front() == L' ' || line.front() == L'\t')) line.erase(line.begin());
        if (line.empty() || line[0] == L'#') continue;
        int y1, m1, d1, y2, m2, d2;
        if (swscanf(line.c_str(), L"%d-%d-%d~%d-%d-%d", &y1, &m1, &d1, &y2, &m2, &d2) == 6) {
            SYSTEMTIME a{}; a.wYear = (WORD)y1; a.wMonth = (WORD)m1; a.wDay = (WORD)d1;
            SYSTEMTIME b{}; b.wYear = (WORD)y2; b.wMonth = (WORD)m2; b.wDay = (WORD)d2;
            FILETIME fa{}, fb{};
            if (SystemTimeToFileTime(&a, &fa) && SystemTimeToFileTime(&b, &fb)) {
                uint64_t ta = ((uint64_t)fa.dwHighDateTime << 32) | fa.dwLowDateTime;
                uint64_t tb = ((uint64_t)fb.dwHighDateTime << 32) | fb.dwLowDateTime;
                if (tb >= ta) {
                    for (uint64_t cur = ta; cur <= tb; cur += 864000000000ULL) {
                        FILETIME f2{ (DWORD)cur, (DWORD)(cur >> 32) };
                        SYSTEMTIME s2{};
                        if (FileTimeToSystemTime(&f2, &s2)) g_holidays.push_back({ s2.wYear, s2.wMonth, s2.wDay });
                    }
                }
            }
        } else if (swscanf(line.c_str(), L"%d-%d-%d", &y1, &m1, &d1) == 3) {
            g_holidays.push_back({ y1, m1, d1 });
        }
    }
}

static bool IsHoliday(int y, int m, int d) {
    for (auto& h : g_holidays)
        if (h.y == y && h.m == m && h.d == d) return true;
    return false;
}

// 高峰判定（参数为“北京时区帧”的纪元秒）：工作日 9:00-12:00、14:00-18:00，节假日除外
static bool PeakAtBeijingSec(int64_t bjSec) {
    SYSTEMTIME st = FromSec(bjSec);
    bool weekend = (st.wDayOfWeek == 0 || st.wDayOfWeek == 6);
    if (weekend) return false;
    if (IsHoliday(st.wYear, st.wMonth, st.wDay)) return false;
    int h = st.wHour;
    return (h >= 9 && h < 12) || (h >= 14 && h < 18);
}

// 找到下一个状态翻转的时刻（北京时区帧，分钟对齐）
static int64_t NextSwitchBeijingSec(int64_t nowBj, bool cur) {
    int64_t base = nowBj - (nowBj % 60);
    for (int i = 1; i <= 20 * 1440; ++i) {
        int64_t cand = base + (int64_t)i * 60;
        if (PeakAtBeijingSec(cand) != cur) return cand;
    }
    return 0;
}

// ---------------------------------------------------------------- 文本工具

static float DpiScale(HWND h) {
    typedef UINT(WINAPI* PFN_GetDpiForWindow)(HWND);
    static PFN_GetDpiForWindow fn = (PFN_GetDpiForWindow)GetProcAddress(GetModuleHandleW(L"user32.dll"), "GetDpiForWindow");
    if (fn && h) {
        UINT d = fn(h);
        if (d) return d / 96.0f;
    }
    return 1.0f;
}

static std::wstring Pad2(int v) {
    if (v < 0) v = 0;
    if (v > 99) v = 99;
    wchar_t b[3] = { (wchar_t)(L'0' + v / 10), (wchar_t)(L'0' + v % 10), 0 };
    return b;
}

static void PickFont() {
    static FontFamily ya(L"Microsoft YaHei UI");
    static FontFamily yh(L"Microsoft YaHei");
    static FontFamily sg(L"Segoe UI");
    if (ya.IsAvailable())      g_fam = &ya;
    else if (yh.IsAvailable()) g_fam = &yh;
    else                       g_fam = &sg;
}

static float MeasureStr(const std::wstring& s, float px, int style) {
    if (!g_fam || !g_mg || s.empty()) return 0.0f;
    Font f(g_fam, px, style, UnitPixel);
    StringFormat sf;
    sf.SetFormatFlags(StringFormatFlagsNoWrap);
    RectF box;
    g_mg->MeasureString(s.c_str(), (INT)s.size(), &f, PointF(0, 0), &sf, &box);
    return box.Width;
}

static void DrawSegments(Graphics& g, const std::vector<Seg>& segs, float px, int style,
                         float centerX, float top, float lineH, bool shadow, float s) {
    float total = 0.0f;
    std::vector<float> w(segs.size(), 0.0f);
    for (size_t i = 0; i < segs.size(); ++i) {
        w[i] = MeasureStr(segs[i].t, px, style);
        total += w[i];
    }
    float x = centerX - total * 0.5f;
    Font f(g_fam, px, style, UnitPixel);
    StringFormat sf;
    sf.SetFormatFlags(StringFormatFlagsNoWrap);
    sf.SetAlignment(StringAlignmentNear);
    sf.SetLineAlignment(StringAlignmentCenter);

    // 纯透明模式下给文字加一圈描边，保证浅色壁纸也能看清
    const bool outline = !g_card;
    const float o = std::max(0.8f, 1.15f * s);

    for (size_t i = 0; i < segs.size(); ++i) {
        if (!segs[i].t.empty()) {
            if (shadow && outline) {
                SolidBrush ob(Color(120, 0, 0, 0));
                const float dx[8] = { -1, 0, 1, -1, 1, -1, 0, 1 };
                const float dy[8] = { -1, -1, -1, 0, 0, 1, 1, 1 };
                for (int ring = 1; ring <= 2; ++ring) {
                    float rr = o * ring;
                    for (int k = 0; k < 8; ++k) {
                        RectF r(x + dx[k] * rr, top + dy[k] * rr, w[i] + 3.0f, lineH);
                        g.DrawString(segs[i].t.c_str(), (INT)segs[i].t.size(), &f, r, &sf, &ob);
                    }
                }
            } else if (shadow) {
                SolidBrush sb(Color(110, 0, 0, 0));
                RectF r2(x + 1.0f * s, top + 2.0f * s, w[i] + 3.0f, lineH);
                g.DrawString(segs[i].t.c_str(), (INT)segs[i].t.size(), &f, r2, &sf, &sb);
            }
            SolidBrush br(segs[i].c);
            RectF r1(x, top, w[i] + 3.0f, lineH);
            g.DrawString(segs[i].t.c_str(), (INT)segs[i].t.size(), &f, r1, &sf, &br);
        }
        x += w[i];
    }
}

static void RoundRectF(Graphics& g, RectF r, float rad, Color fill, Color border) {
    if (rad * 2 > r.Width)  rad = r.Width / 2;
    if (rad * 2 > r.Height) rad = r.Height / 2;
    GraphicsPath p;
    float d = rad * 2;
    p.AddArc(r.X, r.Y, d, d, 180.0f, 90.0f);
    p.AddArc(r.GetRight() - d, r.Y, d, d, 270.0f, 90.0f);
    p.AddArc(r.GetRight() - d, r.GetBottom() - d, d, d, 0.0f, 90.0f);
    p.AddArc(r.X, r.GetBottom() - d, d, d, 90.0f, 90.0f);
    p.CloseFigure();
    if (fill.GetA() > 0) { SolidBrush b(fill); g.FillPath(&b, &p); }
    if (border.GetA() > 0) { Pen pen(border, 1.0f); g.DrawPath(&pen, &p); }
}

// ---------------------------------------------------------------- 窗口设置存取

static void IniWriteInt(const wchar_t* sec, const wchar_t* key, int v) {
    wchar_t buf[32];
    wsprintfW(buf, L"%d", v);
    WritePrivateProfileStringW(sec, key, buf, g_iniPath.c_str());
}

static int IniReadInt(const wchar_t* sec, const wchar_t* key, int def) {
    return (int)GetPrivateProfileIntW(sec, key, def, g_iniPath.c_str());
}

static void SaveSettings() {
    if (!g_main || g_iniPath.empty()) return;
    RECT r{};
    GetWindowRect(g_main, &r);
    IniWriteInt(L"window", L"x", r.left);
    IniWriteInt(L"window", L"y", r.top);
    IniWriteInt(L"window", L"w", r.right - r.left);
    IniWriteInt(L"window", L"h", r.bottom - r.top);
    IniWriteInt(L"view", L"card", g_card ? 1 : 0);
    IniWriteInt(L"view", L"topmost", g_topmost ? 1 : 0);
}

// ---------------------------------------------------------------- 主时钟绘制

struct RenderGuard {
    bool& flag;
    bool  prev;
    explicit RenderGuard(bool& f) : flag(f), prev(f) { f = true; }
    ~RenderGuard() { flag = prev; }
};

static void RenderClock() {
    if (g_inRender) return;                 // UpdateLayeredWindow 会触发 WM_WINDOWPOSCHANGED，防重入
    RenderGuard guard(g_inRender);
    RECT rc{};
    GetClientRect(g_main, &rc);
    const int W = rc.right - rc.left;
    const int H = rc.bottom - rc.top;
    if (W < 8 || H < 8) return;
    if (!g_cv.Ensure(W, H)) return;

    const int64_t nowUtc = NowSec();                 // 真正的“当前时刻”
    const int64_t nowBj  = nowUtc + BJ_OFFSET;       // 北京时区帧
    const SYSTEMTIME lt  = LocalNow();               // 显示用：系统本地时间
    const SYSTEMTIME bj  = FromSec(nowBj);           // 计价用：北京时间

    const bool peak     = PeakAtBeijingSec(nowBj);
    const int64_t nextBj = NextSwitchBeijingSec(nowBj, peak);
    const bool nextPeak  = nextBj ? PeakAtBeijingSec(nextBj) : !peak;

    // ---- 文本内容
    std::wstring dateStr = std::to_wstring(lt.wYear) + L"年" + std::to_wstring(lt.wMonth) + L"月" +
                           std::to_wstring(lt.wDay) + L"日  " + kWeek[lt.wDayOfWeek];
    std::wstring timeStr = Pad2(lt.wHour) + L":" + Pad2(lt.wMinute) + L":" + Pad2(lt.wSecond);

    // 峰谷规则按北京时间的“星期/日期”判断
    bool weekend = (bj.wDayOfWeek == 0 || bj.wDayOfWeek == 6);
    bool holiday = IsHoliday(bj.wYear, bj.wMonth, bj.wDay);

    std::wstring tag;
    if (peak)         tag = L"高峰时段 · 基准价";
    else if (weekend) tag = L"周末 · 全天半价";
    else if (holiday) tag = L"法定节假日 · 全天半价";
    else              tag = L"空闲时段 · 半价";

    int64_t rem = nextBj ? (nextBj - nowBj) : 0;
    if (rem < 0) rem = 0;
    std::wstring cd = Pad2((int)(rem / 3600)) + L":" + Pad2((int)((rem % 3600) / 60)) + L":" + Pad2((int)(rem % 60));

    SYSTEMTIME ns{};
    if (nextBj) ns = FromSec(nextBj);                // 切换时刻 = 北京墙上时间
    std::wstring nextTime = Pad2(ns.wHour) + L":" + Pad2(ns.wMinute);

    // 本地时区不是 UTC+8 时，给切换时刻标上“北京”
    const bool localIsBeijing = (LocalOffsetMinutes() == 480);
    const std::wstring tzTag = localIsBeijing ? L"" : L"北京 ";

    const Color accent  = peak ? C_FENG : C_GU;
    const Color accent2 = nextPeak ? C_FENG : C_GU;

    std::vector<Seg> rows[4];
    rows[0].push_back({ dateStr, C_MID });
    rows[1].push_back({ timeStr, C_TEXT });
    rows[2].push_back({ peak ? L"梁文峰" : L"梁文谷", accent });
    rows[2].push_back({ L"  ", C_DIM });
    rows[2].push_back({ tag, C_DIM });
    rows[3].push_back({ L"距 ", C_DIM });
    rows[3].push_back({ nextPeak ? L"梁文峰" : L"梁文谷", accent2 });
    rows[3].push_back({ L" " + cd, C_MID });
    rows[3].push_back({ L" · " + tzTag + nextTime + (nextPeak ? L" 开峰" : L" 转谷"), C_DIM });

    const float basePx[4] = { 0.115f, 0.340f, 0.140f, 0.100f };
    const int   style[4]  = { FontStyleRegular, FontStyleBold, FontStyleBold, FontStyleRegular };
    const float gapK      = 0.038f;
    const float lineK[4]  = { 1.30f, 1.12f, 1.34f, 1.30f };

    // ---- 自动缩放：同时满足宽度和高度
    auto fits = [&](float s) {
        float total = 0.0f;
        for (int i = 0; i < 4; ++i) {
            float px = basePx[i] * H * s;
            if (px < 1.0f) return false;
            float sum = 0.0f;
            for (auto& sg : rows[i]) sum += MeasureStr(sg.t, px, style[i]);
            if (sum > W * 0.94f) return false;
            total += px * lineK[i];
            if (i < 3) total += gapK * H * s;
        }
        return total <= H * 0.80f;
    };

    float lo = 0.08f, hi = 2.4f;
    for (int it = 0; it < 20; ++it) {
        float mid = (lo + hi) * 0.5f;
        if (fits(mid)) lo = mid; else hi = mid;
    }
    const float s = lo;

    {
        Bitmap bmp(W, H, W * 4, PixelFormat32bppPARGB, (BYTE*)g_cv.bits);
        Graphics g(&bmp);
        g.SetSmoothingMode(SmoothingModeAntiAlias);
        g.SetTextRenderingHint(TextRenderingHintAntiAliasGridFit);
        g.SetPixelOffsetMode(PixelOffsetModeHalf);
        g.SetCompositingMode(CompositingModeSourceOver);
        g.Clear(Color(0, 0, 0, 0));

        if (g_card) {
            float pad = std::max(7.0f, H * 0.055f);
            RoundRectF(g, RectF(pad, pad, W - pad * 2, H - pad * 2), 12.0f * std::max(0.6f, s),
                       C_CARD_BG, C_CARD_LINE);
        }

        float total = 0.0f;
        for (int i = 0; i < 4; ++i) {
            float px = basePx[i] * H * s;
            total += px * lineK[i];
            if (i < 3) total += gapK * H * s;
        }

        float y = (H - total) * 0.5f;
        int r3top = 0, r4bottom = 0;
        for (int i = 0; i < 4; ++i) {
            float px = basePx[i] * H * s;
            float lh = px * lineK[i];
            DrawSegments(g, rows[i], px, style[i], W * 0.5f, y, lh, true, std::max(0.6f, s));
            if (i == 2) r3top = (int)y;
            if (i == 3) r4bottom = (int)(y + lh);
            y += lh;
            if (i < 3) y += gapK * H * s;
        }

        g_statusRect.left   = (LONG)(W * 0.5f - W * 0.47f);
        g_statusRect.right  = (LONG)(W * 0.5f + W * 0.47f);
        g_statusRect.top    = r3top - (LONG)(4 * s);
        g_statusRect.bottom = r4bottom + (LONG)(4 * s);

        if (g_hover) {
            RECT h = g_statusRect;
            InflateRect(&h, (int)(6 * s), (int)(2 * s));
            RoundRectF(g, RectF((float)h.left, (float)h.top,
                                (float)(h.right - h.left), (float)(h.bottom - h.top)),
                       8.0f * std::max(0.6f, s),
                       Color(34, 255, 255, 255), Color(165, accent.GetR(), accent.GetG(), accent.GetB()));
        }
    }

    g_cv.Push(g_main);
    g_canvasW = W;
    g_canvasH = H;
    g_lastSec = (int)lt.wSecond;
    g_dirty = false;
}

// ---------------------------------------------------------------- 价目弹窗

struct PriceRowDef {
    std::wstring model, item, off, peak;
    int kind;   // 0 = 数据, 1 = 表头, 2 = 分组线
};

static std::vector<PriceRowDef> BuildPriceRows() {
    std::vector<PriceRowDef> v;
    v.push_back({ L"模型", L"项目", L"空闲", L"高峰", 1 });
    v.push_back({ L"deepseek-flash",   L"输入 · 缓存命中",   L"0.02", L"0.04", 0 });
    v.push_back({ L"",                 L"输入 · 缓存未命中", L"1",    L"2",    0 });
    v.push_back({ L"",                 L"输出",              L"4",    L"8",    0 });
    v.push_back({ L"", L"", L"", L"", 2 });
    v.push_back({ L"deepseek-v4-pro",  L"输入 · 缓存命中",   L"0.15", L"0.30", 0 });
    v.push_back({ L"",                 L"输入 · 缓存未命中", L"4.5",  L"9.0",  0 });
    v.push_back({ L"",                 L"输出",              L"13.5", L"27.0", 0 });
    return v;
}

static void RenderPrice() {
    const float s      = DpiScale(g_main);
    const float fTitle = 19.0f * s, fSub = 12.0f * s, fHead = 12.0f * s,
                fBody  = 13.5f * s, fFoot = 11.0f * s;
    const float pad = 20.0f * s, colGap = 18.0f * s, rowH = 26.0f * s, grpH = 14.0f * s;

    auto rows = BuildPriceRows();
    float cw[4] = { 0, 0, 0, 0 };
    for (auto& r : rows) {
        if (r.kind == 2) continue;
        float fs = (r.kind == 1) ? fHead : fBody;
        cw[0] = std::max(cw[0], MeasureStr(r.model, fs, FontStyleRegular));
        cw[1] = std::max(cw[1], MeasureStr(r.item,  fs, FontStyleRegular));
        cw[2] = std::max(cw[2], MeasureStr(r.off,   fs, FontStyleRegular));
        cw[3] = std::max(cw[3], MeasureStr(r.peak,  fs, FontStyleRegular));
    }

    const std::wstring sub1 = L"空闲时段 = 高峰价 × 0.5；高峰为工作日 09:00–12:00、14:00–18:00";
    const std::wstring sub2 = L"周末与中国法定节假日全天为低谷（梁文谷值班）";
    const std::wstring foot = L"单位：元 / 百万 tokens　·　点击任意处关闭";
    const std::wstring title = L"DeepSeek API 价目";

    cw[0] += 10.0f * s;   // NoWrap 下留足余量，避免被 RectF 裁掉
    cw[1] += 6.0f * s;
    float tableW = cw[0] + cw[1] + cw[2] + cw[3] + colGap * 3.0f;
    float textW  = std::max({ MeasureStr(sub1, fSub, 0), MeasureStr(sub2, fSub, 0),
                              MeasureStr(foot, fFoot, 0), MeasureStr(title, fTitle, FontStyleBold) });
    float Wf = std::max(tableW, textW) + pad * 2.0f + 8.0f * s;

    float tableH = 0.0f;
    for (auto& r : rows) tableH += (r.kind == 2 ? grpH : rowH);
    float Hf = pad * 2.0f + fTitle * 1.4f + 4 * s + fSub * 1.6f * 2.0f + 12 * s + tableH + 14 * s + fFoot * 1.6f;

    int W = (int)std::ceil(Wf), H = (int)std::ceil(Hf);
    if (!g_pcv.Ensure(W, H)) return;

    {
        Bitmap bmp(W, H, W * 4, PixelFormat32bppPARGB, (BYTE*)g_pcv.bits);
        Graphics g(&bmp);
        g.SetSmoothingMode(SmoothingModeAntiAlias);
        g.SetTextRenderingHint(TextRenderingHintAntiAliasGridFit);
        g.SetPixelOffsetMode(PixelOffsetModeHalf);
        g.SetCompositingMode(CompositingModeSourceOver);
        g.Clear(Color(0, 0, 0, 0));

        RoundRectF(g, RectF(0.5f, 0.5f, W - 1.0f, H - 1.0f), 12.0f * s,
                   Color(246, 15, 17, 21), Color(46, 255, 255, 255));

        StringFormat left;   left.SetAlignment(StringAlignmentNear);
        StringFormat right;  right.SetAlignment(StringAlignmentFar);
        left.SetLineAlignment(StringAlignmentCenter);
        right.SetLineAlignment(StringAlignmentCenter);
        left.SetFormatFlags(StringFormatFlagsNoWrap);
        right.SetFormatFlags(StringFormatFlagsNoWrap);

        auto text = [&](const std::wstring& t, float px, int style, RectF box, Color c, StringFormat* sf) {
            Font f(g_fam, px, style, UnitPixel);
            SolidBrush br(c);
            g.DrawString(t.c_str(), (INT)t.size(), &f, box, sf, &br);
        };

        float y = pad;

        text(title, fTitle, FontStyleBold, RectF(pad, y, W - pad * 2, fTitle * 1.4f),
             Color(255, 242, 246, 252), &left);
        y += fTitle * 1.4f + 4 * s;

        text(sub1, fSub, FontStyleRegular, RectF(pad, y, W - pad * 2, fSub * 1.6f), Color(190, 160, 168, 182), &left);
        y += fSub * 1.6f;
        text(sub2, fSub, FontStyleRegular, RectF(pad, y, W - pad * 2, fSub * 1.6f), Color(190, 160, 168, 182), &left);
        y += fSub * 1.6f + 12 * s;

        float x0 = pad;
        float x1 = x0 + cw[0] + colGap;
        float x2 = x1 + cw[1] + colGap;
        float x3 = x2 + cw[2] + colGap;
        float x4 = W - pad;

        for (auto& r : rows) {
            if (r.kind == 2) {
                Pen pen(Color(34, 255, 255, 255), 1.0f);
                g.DrawLine(&pen, PointF(pad, y + grpH * 0.5f), PointF(W - pad, y + grpH * 0.5f));
                y += grpH;
                continue;
            }
            bool head = (r.kind == 1);
            float fs  = head ? fHead : fBody;
            Color cM  = head ? Color(190, 150, 158, 172) : Color(255, 226, 231, 238);
            Color cI  = head ? Color(190, 150, 158, 172) : Color(200, 190, 198, 212);
            Color cO  = head ? Color(220, 66, 214, 170) : C_GU;
            Color cP  = head ? Color(220, 255, 140, 74) : C_FENG;

            text(r.model, fs, head ? FontStyleBold : FontStyleBold,
                 RectF(x0, y, cw[0] + 2, rowH), cM, &left);
            text(r.item, fs, FontStyleRegular, RectF(x1, y, cw[1] + 2, rowH), cI, &left);
            text(r.off,  fs, FontStyleRegular, RectF(x2, y, cw[2] + 2, rowH), cO, &right);
            text(r.peak, fs, FontStyleRegular, RectF(x3, y, (x4 - x3), rowH), cP, &right);
            y += rowH;
        }

        y += 14 * s;
        text(foot, fFoot, FontStyleRegular, RectF(pad, y, W - pad * 2, fFoot * 1.6f), Color(150, 148, 156, 168), &left);
    }

    RECT mr{};
    GetWindowRect(g_main, &mr);
    int x = mr.left;
    int yPos = mr.bottom + (int)(8 * s);

    MONITORINFO mi{};
    mi.cbSize = sizeof(MONITORINFO);
    HMONITOR mon = MonitorFromWindow(g_main, MONITOR_DEFAULTTONEAREST);
    if (GetMonitorInfoW(mon, &mi)) {
        if (yPos + H > mi.rcWork.bottom) yPos = mr.top - H - (int)(8 * s);
        if (yPos < mi.rcWork.top) yPos = mi.rcWork.top + 8;
        if (x + W > mi.rcWork.right)  x = mi.rcWork.right - W - 8;
        if (x < mi.rcWork.left) x = mi.rcWork.left + 8;
    }

    SetWindowPos(g_price, HWND_TOPMOST, x, yPos, W, H, SWP_NOACTIVATE | SWP_SHOWWINDOW);
    g_pcv.Push(g_price);
    g_priceShown = true;
    g_priceShownAt = GetTickCount();
}

static void HidePrice() {
    if (g_price && g_priceShown) {
        ShowWindow(g_price, SW_HIDE);
        g_priceShown = false;
    }
}

static void TogglePrice() {
    if (g_priceShown) HidePrice(); else RenderPrice();
}

// ---------------------------------------------------------------- 右键菜单

enum { IDM_PRICE = 40001, IDM_CARD, IDM_TOPMOST, IDM_RESET, IDM_ABOUT, IDM_QUIT };

static void ResetGeometry() {
    float s = DpiScale(g_main);
    int W = (int)(360 * s), H = (int)(176 * s);
    RECT work{};
    SystemParametersInfoW(SPI_GETWORKAREA, 0, &work, 0);
    int x = work.right - W - (int)(28 * s);
    int y = work.top + (int)(28 * s);
    SetWindowPos(g_main, g_topmost ? HWND_TOPMOST : HWND_NOTOPMOST, x, y, W, H, SWP_NOACTIVATE);
    SaveSettings();
    RenderClock();
}

static void ShowMenu() {
    HMENU m = CreatePopupMenu();
    AppendMenuW(m, MF_STRING, IDM_PRICE, L"价目表…");
    AppendMenuW(m, MF_SEPARATOR, 0, nullptr);
    AppendMenuW(m, MF_STRING | (g_card ? MF_CHECKED : 0), IDM_CARD, L"背景卡片");
    AppendMenuW(m, MF_STRING | (g_topmost ? MF_CHECKED : 0), IDM_TOPMOST, L"总在最前");
    AppendMenuW(m, MF_SEPARATOR, 0, nullptr);
    AppendMenuW(m, MF_STRING, IDM_RESET, L"恢复默认位置和大小");
    AppendMenuW(m, MF_STRING, IDM_ABOUT, L"关于");
    AppendMenuW(m, MF_STRING, IDM_QUIT, L"退出");

    POINT p{};
    GetCursorPos(&p);
    SetForegroundWindow(g_main);
    int cmd = (int)TrackPopupMenu(m, TPM_RETURNCMD | TPM_RIGHTBUTTON, p.x, p.y, 0, g_main, nullptr);
    DestroyMenu(m);

    switch (cmd) {
    case IDM_PRICE:
        RenderPrice();
        break;
    case IDM_CARD:
        g_card = !g_card;
        SaveSettings();
        RenderClock();
        break;
    case IDM_TOPMOST:
        g_topmost = !g_topmost;
        SetWindowPos(g_main, g_topmost ? HWND_TOPMOST : HWND_NOTOPMOST,
                     0, 0, 0, 0, SWP_NOMOVE | SWP_NOSIZE | SWP_NOACTIVATE);
        SaveSettings();
        break;
    case IDM_RESET:
        ResetGeometry();
        break;
    case IDM_ABOUT:
        MessageBoxW(g_main, kAboutText, L"关于 · 梁文时钟", MB_OK | MB_ICONINFORMATION);
        break;
    case IDM_QUIT:
        DestroyWindow(g_main);
        break;
    default:
        break;
    }
}

// ---------------------------------------------------------------- 窗口过程

static LRESULT CALLBACK PriceProc(HWND hwnd, UINT msg, WPARAM wp, LPARAM lp) {
    switch (msg) {
    case WM_LBUTTONDOWN:
    case WM_RBUTTONDOWN:
        HidePrice();
        return 0;
    case WM_ERASEBKGND:
        return 1;
    case WM_MOUSEACTIVATE:
        return MA_NOACTIVATE;
    }
    return DefWindowProcW(hwnd, msg, wp, lp);
}

static LRESULT CALLBACK MainProc(HWND hwnd, UINT msg, WPARAM wp, LPARAM lp) {
    switch (msg) {
    case WM_CREATE: {
        SetTimer(hwnd, 1, 100, nullptr);
        return 0;
    }
    case WM_TIMER: {
        if (wp == 1) {
            SYSTEMTIME st = LocalNow();
            if (g_dirty || (int)st.wSecond != g_lastSec) RenderClock();
        }
        return 0;
    }
    case WM_NCHITTEST: {
        POINT p{ GET_X_LPARAM(lp), GET_Y_LPARAM(lp) };
        RECT wr{};
        GetWindowRect(hwnd, &wr);
        int m = (int)(6 * DpiScale(hwnd));
        bool L = p.x < wr.left + m, R = p.x >= wr.right - m;
        bool T = p.y < wr.top + m,  B = p.y >= wr.bottom - m;
        if (T && L) return HTTOPLEFT;
        if (T && R) return HTTOPRIGHT;
        if (B && L) return HTBOTTOMLEFT;
        if (B && R) return HTBOTTOMRIGHT;
        if (L) return HTLEFT;
        if (R) return HTRIGHT;
        if (T) return HTTOP;
        if (B) return HTBOTTOM;

        POINT c = p;
        ScreenToClient(hwnd, &c);
        if (PtInRect(&g_statusRect, c)) return HTCLIENT;
        return HTCAPTION;
    }
    case WM_SETCURSOR: {
        if (LOWORD(lp) == HTCLIENT) {
            POINT c{};
            GetCursorPos(&c);
            ScreenToClient(hwnd, &c);
            if (PtInRect(&g_statusRect, c)) {
                SetCursor(LoadCursorW(nullptr, IDC_HAND));
                return TRUE;
            }
        }
        break;
    }
    case WM_MOUSEMOVE: {
        POINT c{ GET_X_LPARAM(lp), GET_Y_LPARAM(lp) };
        bool in = PtInRect(&g_statusRect, c) != 0;
        if (in != g_hover) {
            g_hover = in;
            RenderClock();
        }
        TRACKMOUSEEVENT tme{ sizeof(TRACKMOUSEEVENT), TME_LEAVE, hwnd, 0 };
        TrackMouseEvent(&tme);
        return 0;
    }
    case WM_MOUSELEAVE: {
        if (g_hover) { g_hover = false; RenderClock(); }
        return 0;
    }
    case WM_LBUTTONUP: {
        POINT c{ GET_X_LPARAM(lp), GET_Y_LPARAM(lp) };
        if (PtInRect(&g_statusRect, c)) TogglePrice();
        return 0;
    }
    case WM_NCRBUTTONUP:
        if (wp == HTCAPTION || wp == HTCLIENT) { ShowMenu(); return 0; }
        break;
    case WM_RBUTTONUP: {
        POINT c{ GET_X_LPARAM(lp), GET_Y_LPARAM(lp) };
        if (PtInRect(&g_statusRect, c)) { ShowMenu(); return 0; }
        break;
    }
    case WM_NCLBUTTONDBLCLK:
        return 0;                       // 忽略双击最大化
    case WM_SYSCOMMAND:
        if ((wp & 0xFFF0) == SC_MAXIMIZE) return 0;
        break;
    case WM_GETMINMAXINFO: {
        MINMAXINFO* mmi = (MINMAXINFO*)lp;
        float s = DpiScale(hwnd);
        mmi->ptMinTrackSize.x = (LONG)(200 * s);
        mmi->ptMinTrackSize.y = (LONG)(110 * s);
        return 0;
    }
    case WM_SIZE: {
        int nw = LOWORD(lp), nh = HIWORD(lp);
        if (nw == g_canvasW && nh == g_canvasH) break;
        HidePrice();
        g_dirty = true;
        RenderClock();
        break;
    }
    case WM_MOVE:
        if (GetTickCount() - g_priceShownAt > 400) HidePrice();   // 防止刚弹出就被误关
        break;
    case WM_EXITSIZEMOVE:
        SaveSettings();
        break;
    case WM_DPICHANGED: {
        RECT* r = (RECT*)lp;
        SetWindowPos(hwnd, nullptr, r->left, r->top, r->right - r->left, r->bottom - r->top,
                     SWP_NOZORDER | SWP_NOACTIVATE);
        return 0;
    }
    case WM_DISPLAYCHANGE:
    case WM_THEMECHANGED:
        g_dirty = true;
        return 0;
    case WM_ERASEBKGND:
        return 1;
    case WM_DESTROY:
        SaveSettings();
        KillTimer(hwnd, 1);
        PostQuitMessage(0);
        return 0;
    }
    return DefWindowProcW(hwnd, msg, wp, lp);
}

// ---------------------------------------------------------------- 入口

static void InitDpi() {
    typedef BOOL(WINAPI* PFN_SetCtx)(HANDLE);
    HMODULE u = GetModuleHandleW(L"user32.dll");
    auto fn = (PFN_SetCtx)GetProcAddress(u, "SetProcessDpiAwarenessContext");
    if (fn) {
        if (!fn((HANDLE)-4)) fn((HANDLE)-3);   // PER_MONITOR_AWARE_V2 -> V1
    } else {
        SetProcessDPIAware();
    }
}

static std::wstring ExeDir() {
    wchar_t p[MAX_PATH] = { 0 };
    GetModuleFileNameW(nullptr, p, MAX_PATH);
    std::wstring s = p;
    size_t k = s.find_last_of(L"\\/");
    return (k == std::wstring::npos) ? std::wstring(L".") : s.substr(0, k);
}

int WINAPI wWinMain(HINSTANCE inst, HINSTANCE, LPWSTR, int) {
    g_inst = inst;
    InitDpi();

    GdiplusStartupInput gsi;
    if (GdiplusStartup(&g_token, &gsi, nullptr) != Ok) return 1;

    PickFont();
    g_measureBmp = std::make_unique<Bitmap>(8, 8, PixelFormat32bppPARGB);
    g_mg = new Graphics(g_measureBmp.get());
    g_mg->SetTextRenderingHint(TextRenderingHintAntiAliasGridFit);

    std::wstring dir = ExeDir();
    g_iniPath = dir + L"\\liangwengu-clock.ini";
    LoadHolidays(dir);

    // 设置
    float dpi = DpiScale(nullptr);
    int defW = (int)(360 * dpi), defH = (int)(176 * dpi);
    int x = IniReadInt(L"window", L"x", INT_MIN);
    int y = IniReadInt(L"window", L"y", INT_MIN);
    int w = IniReadInt(L"window", L"w", defW);
    int h = IniReadInt(L"window", L"h", defH);
    g_card    = IniReadInt(L"view", L"card", 1) != 0;
    g_topmost = IniReadInt(L"view", L"topmost", 1) != 0;

    RECT work{};
    SystemParametersInfoW(SPI_GETWORKAREA, 0, &work, 0);
    if (x == INT_MIN || y == INT_MIN) {
        x = work.right - w - (int)(28 * dpi);
        y = work.top + (int)(28 * dpi);
    }
    if (w < 200) w = defW;
    if (h < 110) h = defH;

    WNDCLASSEXW wcMain{};
    wcMain.cbSize        = sizeof(wcMain);
    wcMain.style         = 0;
    wcMain.lpfnWndProc   = MainProc;
    wcMain.hInstance     = inst;
    wcMain.hCursor       = LoadCursorW(nullptr, IDC_ARROW);
    wcMain.hIcon         = LoadIconW(nullptr, IDI_APPLICATION);
    wcMain.lpszClassName = L"LiangWenGuClock";
    if (!RegisterClassExW(&wcMain)) return 1;

    WNDCLASSEXW wcPrice{};
    wcPrice.cbSize        = sizeof(wcPrice);
    wcPrice.lpfnWndProc   = PriceProc;
    wcPrice.hInstance     = inst;
    wcPrice.hCursor       = LoadCursorW(nullptr, IDC_ARROW);
    wcPrice.lpszClassName = L"LiangWenGuClockPrice";
    if (!RegisterClassExW(&wcPrice)) return 1;

    g_main = CreateWindowExW(
        WS_EX_LAYERED | WS_EX_TOOLWINDOW | (g_topmost ? WS_EX_TOPMOST : 0),
        L"LiangWenGuClock", L"梁文谷时钟", WS_POPUP,
        x, y, w, h, nullptr, nullptr, inst, nullptr);
    if (!g_main) return 1;

    g_price = CreateWindowExW(
        WS_EX_LAYERED | WS_EX_TOOLWINDOW | WS_EX_NOACTIVATE | WS_EX_TOPMOST,
        L"LiangWenGuClockPrice", L"价目表", WS_POPUP,
        0, 0, 10, 10, nullptr, nullptr, inst, nullptr);
    if (!g_price) return 1;

    RenderClock();
    ShowWindow(g_main, SW_SHOWNOACTIVATE);
    UpdateWindow(g_main);

    MSG msg{};
    while (GetMessageW(&msg, nullptr, 0, 0) > 0) {
        TranslateMessage(&msg);
        DispatchMessageW(&msg);
    }

    if (g_mg) { delete g_mg; g_mg = nullptr; }
    g_measureBmp.reset();
    GdiplusShutdown(g_token);
    return 0;
}
