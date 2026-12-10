// ConvictionNoMarkExecute - Ultimate ASI Loader plugin for Splinter Cell: Conviction (PC, Conviction_game.exe retail
// 1.04 and the Ubisoft Connect 2015 build; addresses in the comments below are retail).
//
// DisableMarkExecute=1 turns Mark & Execute off: nothing can be marked (no target highlight, no mark
// added, scripted marks refused) and no execution can start, whatever the execution tokens say.
//
// Story exemptions: while one of the sequences named in AllowDuringSequences is running, Mark &
// Execute behaves as in the vanilla game, so scenes that wait for marks or an execution do not
// lock up (Merchant's Street Market flashback and M&E tutorial, the White House before Reed).
// AllowRetribution=1 also gives vanilla Mark & Execute while retribution mode is on (tracked through
// the manager's StartRetribution +0x100 / StopRetribution +0x104 / Init +0x68 slots).
// AllowSpotterMarks=1 lets the Washington Monument script mark the three spotters (only AddMark /
// CanMark calls with force != 0, so the player still cannot mark or execute).
// HideMarkCounters=1 removes the HUD mark counters (chevrons) whenever Mark & Execute is blocked:
// slot +0x78 (MaxMarks) returns 0 to the FlashHudMarkerManager code only.
// Marks left over when Mark & Execute becomes blocked are cleared from the manager's Tick (slot +0x6C).
//
// It overrides other mods and cheats that turn Mark & Execute on:
//   * The UEPLMarkManager vtable slots below point to this plugin's gates, so code patches inside
//     the original functions (for example the Cheat Engine "Execute On" nop at 0x774238) are only
//     reached in an exempt sequence.
//   * The entry of each original function gets a jmp to the same gate, so a mod that put its own
//     function in a slot and calls the original, or that calls the original directly, goes through
//     the gate too. A jmp hook another plugin placed on one of these entries is replaced. When the
//     gate lets a call through it runs the vanilla code (a copy of the vanilla prologue), never the
//     other plugin's hook.
//   * A watchdog thread puts both back if anything changes them later (another ASI loaded after
//     this one, or a trainer attached at run time).
//
// UEPLMarkManager (vtable 0x10A9A9C, see notes\mark-execute.md):
//   +0x070  FindMarkTarget(int, int)            0x7763A0  ret 8    target under the reticle
//   +0x074  TryMark()                           0x7742AD  ret      mark button
//   +0x0A0  CanExecute()                        0x77422A  ret      flags+0xC0 & 0x20 || tokens(+0x5C) > 0
//   +0x0B0  IsExecuteAvailable()                0x77423E  ret      HUD / input check, calls +0xA0
//   +0x0C4  Execute(int)                        0x7777BA  ret 4    starts the execution
//   +0x128  AddMark(AEPawn*, int force)         0x777252  ret 8    the only code that adds a mark
//   +0x12C  CanMark(AEPawn*, int force, int*)   0x7747C0  ret 0xC  third arg: failure reason
// None of them is called directly; every call goes through the vtable.
//
// Sequences (SEQSequence, vtable 0x11475CC): every start goes through SEQSequence::Start 0xAD1819
// (__thiscall, no args). The name is an FName dword at +0x40 (index | number << 19), the state an int
// at +0xD0 (2, 3, 5 = active; see 0xAD0537). FName(const char*, EFindName) is 0x458F10 (ret 8).
//
// Co-op: both PCs run the whole simulation (lockstep), so every gate must decide the same on both. The
// fallback sequence scan is timed by the level's TimeSeconds (not the PC clock) and only run from the
// simulation's gates, never from the HUD; per-level state is dropped when the level changes.

#define WIN32_LEAN_AND_MEAN
#include <windows.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdarg.h>
#include <share.h>
#include <intrin.h>
#include "scc.h"

using scc::g_log;
using scc::OpenLog;
using scc::Log;

namespace {

// scc::VA(retail 1.04, Ubisoft Connect 2015): the running build's address, 0 on any other build.
// ByBuild: the same for expected bytes that differ between the builds (absolute addresses inside them).
const char* ByBuild(const char* retail, const char* ubi) {
    return scc::UbiLayout() ? ubi : retail;
}

const DWORD VT_PLMarkManager = scc::VA(0x010A9A9C, 0x010A9AF4);
const DWORD FN_SeqStart = scc::VA(0x00AD1819, 0x00AD1F31);
const DWORD FN_FNameCtor = scc::VA(0x00458F10, 0x004596CE);
constexpr DWORD SEQ_Name = 0x40;
constexpr DWORD SEQ_State = 0xD0;
const DWORD VT_SEQSequence = scc::VA(0x011475CC, 0x0114759C);
const DWORD VA_SeqObjects = scc::VA(0x0148C474, 0x0148D574);  // TArray<SEQ object*>: data, count

char g_dir[MAX_PATH];
char g_ini[MAX_PATH];

size_t ParseHex(const char* hex, BYTE* out, size_t max) {
    size_t n = 0;
    for (const char* h = hex; *h && n < max;) {
        while (*h == ' ') ++h;
        if (!*h) break;
        char b[3] = {h[0], h[1], 0};
        out[n++] = (BYTE)strtoul(b, nullptr, 16);
        h += 2;
    }
    return n;
}

bool CheckBytes(DWORD va, const char* hex) {
    hex = scc::SteamPattern(va, hex);
    BYTE want[64];
    size_t n = ParseHex(hex, want, sizeof(want));
    __try {
        return !memcmp(reinterpret_cast<const void*>(va), want, n);
    } __except (EXCEPTION_EXECUTE_HANDLER) {
        return false;
    }
}

bool Write(DWORD at, const void* bytes, size_t n, bool code) {
    DWORD old;
    if (!VirtualProtect(reinterpret_cast<void*>(at), n, PAGE_EXECUTE_READWRITE, &old)) return false;
    memcpy(reinterpret_cast<void*>(at), bytes, n);
    VirtualProtect(reinterpret_cast<void*>(at), n, old, &old);
    if (code) FlushInstructionCache(GetCurrentProcess(), reinterpret_cast<void*>(at), n);
    return true;
}

BYTE* g_exec = nullptr;  // trampolines
size_t g_execUsed = 0;

// Copy of `len` vanilla prologue bytes followed by a jmp back to fn + len.
void* MakeTrampoline(DWORD fn, const BYTE* prologue, size_t len) {
    if (!g_exec) {
        g_exec = static_cast<BYTE*>(VirtualAlloc(nullptr, 4096, MEM_COMMIT | MEM_RESERVE, PAGE_EXECUTE_READWRITE));
        if (!g_exec) return nullptr;
    }
    if (g_execUsed + len + 5 > 4096) return nullptr;
    BYTE* t = g_exec + g_execUsed;
    memcpy(t, prologue, len);
    t[len] = 0xE9;
    *reinterpret_cast<DWORD*>(t + len + 1) = (fn + len) - reinterpret_cast<DWORD>(t + len + 5);
    g_execUsed += (len + 5 + 15) & ~15u;
    FlushInstructionCache(GetCurrentProcess(), t, len + 5);
    return t;
}

// ---------------------------------------------------------------------------------------------
// Exempt sequences
// ---------------------------------------------------------------------------------------------
constexpr int MAX_NAMES = 16;
enum { MODE_FULL = 1, MODE_SCRIPTMARKS = 2 };  // vanilla M&E / only marks the script forces (AddMark force=1)
char g_names[MAX_NAMES][128];
DWORD g_nameIds[MAX_NAMES];  // FName dword, 0 until the name exists (its map is loaded)
int g_nameMode[MAX_NAMES];
int g_nNames = 0;

struct Tracked {
    BYTE* seq;
    DWORD vt;
    DWORD name;
    int idx;
};
constexpr int MAX_TRACKED = 32;
Tracked g_tracked[MAX_TRACKED];
int g_nTracked = 0;
int g_lastAllowed = -1;  // for logging transitions

using FNameCtorFn = void(__fastcall*)(DWORD* out, void* edx, const char* s, int findType);

void ResolveNames() {
    for (int i = 0; i < g_nNames; ++i) {
        if (g_nameIds[i]) continue;
        DWORD id = 0;
        __try {
            reinterpret_cast<FNameCtorFn>(FN_FNameCtor)(&id, nullptr, g_names[i], 0);  // 0 = find, never adds
        } __except (EXCEPTION_EXECUTE_HANDLER) {
            id = 0;
        }
        if (id) {
            g_nameIds[i] = id;
            Log("Exempt sequence name %s resolved (FName %08lX)", g_names[i], id);
        }
    }
}

bool TrackedValid(const Tracked& t, bool requireActive) {
    __try {
        if (*reinterpret_cast<DWORD*>(t.seq) != t.vt) return false;
        if (*reinterpret_cast<DWORD*>(t.seq + SEQ_Name) != t.name) return false;
        if (!requireActive) return true;
        int st = *reinterpret_cast<int*>(t.seq + SEQ_State);
        return st == 2 || st == 3 || st == 5;
    } __except (EXCEPTION_EXECUTE_HANDLER) {
        return false;
    }
}

void Track(BYTE* seq, int idx) {
    for (int i = 0; i < g_nTracked; ++i)
        if (g_tracked[i].seq == seq) {
            g_tracked[i].vt = *reinterpret_cast<DWORD*>(seq);
            g_tracked[i].name = g_nameIds[idx];
            g_tracked[i].idx = idx;
            return;
        }
    if (g_nTracked == MAX_TRACKED) {  // drop objects that are gone (previous maps)
        int n = 0;
        for (int i = 0; i < g_nTracked; ++i)
            if (TrackedValid(g_tracked[i], false)) g_tracked[n++] = g_tracked[i];
        g_nTracked = n;
        if (g_nTracked == MAX_TRACKED) g_nTracked = 0;
    }
    g_tracked[g_nTracked++] = {seq, *reinterpret_cast<DWORD*>(seq), g_nameIds[idx], idx};
}

// The level's game time (LevelInfo TimeSeconds, the same on both co-op PCs) and identity, read through
// GetEchelonLevelInfo 0x5817C7 -> +0x130 LevelInfo -> +0x688. g_levelOk: that accessor has the expected bytes.
const DWORD FN_LevelInfo = scc::VA(0x005817C7, 0x00581D3F);
constexpr DWORD ELI_LevelInfo = 0x130;
constexpr DWORD LI_TimeSeconds = 0x688;
bool g_levelOk = false;

bool LevelNow(BYTE** level, float* time) {
    *level = nullptr;
    *time = 0.0f;
    if (!g_levelOk) return false;
    __try {
        BYTE* eli = reinterpret_cast<BYTE* (__cdecl*)()>(FN_LevelInfo)();
        BYTE* li = eli ? *reinterpret_cast<BYTE**>(eli + ELI_LevelInfo) : nullptr;
        if (!li) return false;
        *level = li;
        *time = *reinterpret_cast<float*>(li + LI_TimeSeconds);
        return true;
    } __except (EXCEPTION_EXECUTE_HANDLER) {
        return false;
    }
}

// Fallback for sequences that became active without SEQSequence::Start (e.g. restored from a
// checkpoint): look through the SEQ object table (TArray at 0x148C474, count at 0x148C478).
// Only the simulation's gates scan (never the HUD), at most every 0.5 s of level time, so both co-op PCs
// scan at the same ticks. Without the level time it scans on every call (still the same on both PCs).
float g_lastScan = -1.0f;

void ScanSequences() {
    BYTE* level;
    float now;
    if (LevelNow(&level, &now)) {
        if (g_lastScan >= 0.0f && now >= g_lastScan && now - g_lastScan < 0.5f) return;
        g_lastScan = now;
    }
    ResolveNames();
    __try {
        BYTE** objs = *reinterpret_cast<BYTE***>(VA_SeqObjects);
        int count = *reinterpret_cast<int*>(VA_SeqObjects + 4);
        if (!objs || count <= 0 || count > 0x400000) return;
        for (int k = 0; k < count; ++k) {
            BYTE* o = objs[k];
            if (!o || *reinterpret_cast<DWORD*>(o) != VT_SEQSequence) continue;
            DWORD name = *reinterpret_cast<DWORD*>(o + SEQ_Name);
            for (int i = 0; i < g_nNames; ++i)
                if (g_nameIds[i] && g_nameIds[i] == name) {
                    int st = *reinterpret_cast<int*>(o + SEQ_State);
                    if (st == 2 || st == 3 || st == 5) {
                        Track(o, i);
                        Log("Exempt sequence %s found active (%p)", g_names[i], o);
                    }
                    break;
                }
        }
    } __except (EXCEPTION_EXECUTE_HANDLER) {
    }
}

// Modes of the active exempt sequences (bit mask), and the first active one of each mode.
int ActiveModes(int* whoFull, int* whoMarks) {
    int mask = 0;
    for (int i = 0; i < g_nTracked; ++i) {
        if (!TrackedValid(g_tracked[i], true)) continue;
        int idx = g_tracked[i].idx, m = g_nameMode[idx];
        if ((m & MODE_FULL) && !(mask & MODE_FULL)) *whoFull = idx;
        if ((m & MODE_SCRIPTMARKS) && !(mask & MODE_SCRIPTMARKS)) *whoMarks = idx;
        mask |= m;
    }
    return mask;
}

// ---------------------------------------------------------------------------------------------
// Retribution mode: tracked through the manager's own Start / Stop / Init slots
// ---------------------------------------------------------------------------------------------
bool g_allowRetribution = true;
constexpr int MAX_RETRI = 4;
void* g_retri[MAX_RETRI];  // managers in retribution mode
int g_retriNext = 0;       // slot reused when all are taken

// Forgets per-level state when the level changes. Called before every use or change of that state, so
// both co-op PCs drop it at the same point of the simulation, whatever extra calls the HUD makes.
//   * another LevelInfo, or a level time that went back to the first seconds: a new map (the same address
//     can come back), so the retribution managers are forgotten;
//   * any level time that went back (checkpoint load): tracked sequences are found again by the scan.
BYTE* g_seenLevel = nullptr;
float g_seenTime = 0.0f;

void CheckLevel() {
    BYTE* level;
    float t;
    if (!LevelNow(&level, &t)) return;
    bool newMap = level != g_seenLevel || (t < g_seenTime && t < 2.0f);
    bool rewound = t < g_seenTime;
    g_seenLevel = level;
    g_seenTime = t;
    if (!newMap && !rewound) return;
    g_nTracked = 0;
    g_lastScan = -1.0f;
    if (!newMap) return;
    bool had = false;
    for (void*& m : g_retri) {
        had = had || m;
        m = nullptr;
    }
    if (had) Log("New level: retribution mode forgotten");
}

bool InRetribution(void* mgr) {
    if (!g_allowRetribution || !mgr) return false;
    for (void* m : g_retri)
        if (m == mgr) return true;
    return false;
}

void SetRetribution(void* mgr, bool on, const char* why) {
    CheckLevel();
    for (void*& m : g_retri)
        if (m == mgr) {
            if (!on) {
                m = nullptr;
                Log("Retribution mode ended (%s, manager %p): Mark & Execute disabled again", why, mgr);
            }
            return;
        }
    if (!on) return;
    void** slot = nullptr;
    for (void*& m : g_retri)
        if (!m) {
            slot = &m;
            break;
        }
    if (!slot) {  // all taken (managers that went away without a Stop): reuse the oldest-written slot
        slot = &g_retri[g_retriNext];
        g_retriNext = (g_retriNext + 1) % MAX_RETRI;
    }
    *slot = mgr;
    Log("Retribution mode started (manager %p): Mark & Execute allowed", mgr);
}

int g_lastState = -1;  // for logging transitions
volatile bool g_disableOn = true;  // DisableMarkExecute (0 after a ConvictionReload: every gate runs vanilla)

// Decides whether a gate runs the vanilla code. `scriptMark` = AddMark / CanMark with force != 0.
// `scan` = false for the HUD, which runs per rendered frame on this PC only: it never scans, so the
// tracked sequences only change at points of the simulation both co-op PCs share.
bool Allowed(void* mgr, bool scriptMark, bool scan = true) {
    if (!g_disableOn) return true;
    CheckLevel();
    if (InRetribution(mgr)) return true;
    if (!g_nNames) return false;
    int whoFull = -1, whoMarks = -1;
    int mask = ActiveModes(&whoFull, &whoMarks);
    if (!(mask & MODE_FULL) && scan) {
        ScanSequences();
        mask = ActiveModes(&whoFull, &whoMarks);
    }
    if (mask != g_lastState) {
        if (g_lastState != -1 || mask) {
            if (mask & MODE_FULL) Log("Mark & Execute allowed: sequence %s is running", g_names[whoFull]);
            else if (mask & MODE_SCRIPTMARKS)
                Log("Scripted marks allowed: sequence %s is running (player marking and executions stay off)",
                    g_names[whoMarks]);
            else Log("Mark & Execute disabled again");
        }
        g_lastState = mask;
    }
    if (mask & MODE_FULL) return true;
    return scriptMark && (mask & MODE_SCRIPTMARKS);
}

using SeqStartFn = void(__fastcall*)(void* seq, void* edx);
SeqStartFn g_origSeqStart;

void __fastcall Hook_SeqStart(void* seq, void* edx) {
    g_origSeqStart(seq, edx);
    if (!g_nNames || !seq) return;
    __try {
        CheckLevel();  // before Track, like every other change of the tracked list
        ResolveNames();
        DWORD name = *reinterpret_cast<DWORD*>(static_cast<BYTE*>(seq) + SEQ_Name);
        for (int i = 0; i < g_nNames; ++i)
            if (g_nameIds[i] && g_nameIds[i] == name) {
                Track(static_cast<BYTE*>(seq), i);
                Log("Exempt sequence %s started (%p)", g_names[i], seq);
                break;
            }
    } __except (EXCEPTION_EXECUTE_HANDLER) {
    }
}

int g_seqHook = 0;  // 0 not tried, 1 installed, -1 failed

bool InstallSeqHook() {
    if (g_seqHook) return g_seqHook > 0;
    g_seqHook = -1;
    BYTE* at = reinterpret_cast<BYTE*>(FN_SeqStart);
    if (at[0] == 0xE9) {  // another plugin hooked it first: chain to it
        g_origSeqStart = reinterpret_cast<SeqStartFn>(FN_SeqStart + 5 + *reinterpret_cast<int*>(at + 1));
        Log("SEQSequence::Start already hooked (-> %p); chaining", g_origSeqStart);
    } else {
        // push ebp; lea ebp,[esp-78h]  (5 bytes, position independent)
        if (!CheckBytes(FN_SeqStart, "55 8D 6C 24 88 81 EC A8 00 00 00 53 56 8B F1 E8")) {
            Log("SEQSequence::Start at %08lX has unexpected bytes; story exemptions off", FN_SeqStart);
            return false;
        }
        g_origSeqStart = reinterpret_cast<SeqStartFn>(MakeTrampoline(FN_SeqStart, at, 5));
        if (!g_origSeqStart) return false;
    }
    BYTE j[5] = {0xE9};
    *reinterpret_cast<DWORD*>(j + 1) = reinterpret_cast<DWORD>(&Hook_SeqStart) - (FN_SeqStart + 5);
    if (!Write(FN_SeqStart, j, 5, true)) return false;
    g_seqHook = 1;
    return true;
}

// ---------------------------------------------------------------------------------------------
// Gates (__fastcall with a dummy edx = __thiscall; the callee pops the stack arguments)
// ---------------------------------------------------------------------------------------------
using FindMarkTargetFn = void*(__fastcall*)(void*, void*, int, int);
using NoArgFn = int(__fastcall*)(void*, void*);
using ExecuteFn = int(__fastcall*)(void*, void*, int);
using AddMarkFn = int(__fastcall*)(void*, void*, void*, int);
using CanMarkFn = int(__fastcall*)(void*, void*, void*, int, int*);

enum { P_FindMarkTarget, P_TryMark, P_CanExecute, P_IsExecuteAvailable, P_Execute, P_AddMark, P_CanMark, P_COUNT };
void* g_orig[P_COUNT];  // trampolines into the vanilla code

// The FlashHudMarkerManager code (per rendered frame, this PC only). Its calls never scan.
// Ubisoft Connect: the same code 0x15F lower (its MaxMarks / IsExecuteAvailable calls all moved by -0x15F).
const DWORD HUD_MarkersBegin = scc::VA(0x00D96000, 0x00D95EA1), HUD_MarkersEnd = scc::VA(0x00D99000, 0x00D98EA1);
bool FromHud(void* ret) {
    DWORD from = reinterpret_cast<DWORD>(ret);
    return from >= HUD_MarkersBegin && from < HUD_MarkersEnd;
}

void* __fastcall Gate_FindMarkTarget(void* self, void* edx, int a, int b) {
    return Allowed(self, false, !FromHud(_ReturnAddress()))
               ? reinterpret_cast<FindMarkTargetFn>(g_orig[P_FindMarkTarget])(self, edx, a, b)
               : nullptr;
}
int __fastcall Gate_TryMark(void* self, void* edx) {
    return Allowed(self, false) ? reinterpret_cast<NoArgFn>(g_orig[P_TryMark])(self, edx) : 0;
}
int __fastcall Gate_CanExecute(void* self, void* edx) {
    return Allowed(self, false) ? reinterpret_cast<NoArgFn>(g_orig[P_CanExecute])(self, edx) : 0;
}
// Also polled by the HUD (0xD97EC9, 0xD983ED, 0xD983FA, 0xD98807).
int __fastcall Gate_IsExecuteAvailable(void* self, void* edx) {
    return Allowed(self, false, !FromHud(_ReturnAddress()))
               ? reinterpret_cast<NoArgFn>(g_orig[P_IsExecuteAvailable])(self, edx)
               : 0;
}
int __fastcall Gate_Execute(void* self, void* edx, int a) {
    return Allowed(self, false) ? reinterpret_cast<ExecuteFn>(g_orig[P_Execute])(self, edx, a) : 0;
}
// force != 0 only from scripts (PlayerMark with an Object); the mark button's TryMark passes 0.
int __fastcall Gate_AddMark(void* self, void* edx, void* pawn, int force) {
    return Allowed(self, force != 0) ? reinterpret_cast<AddMarkFn>(g_orig[P_AddMark])(self, edx, pawn, force) : 0;
}
int __fastcall Gate_CanMark(void* self, void* edx, void* pawn, int force, int* reason) {
    if (Allowed(self, force != 0))
        return reinterpret_cast<CanMarkFn>(g_orig[P_CanMark])(self, edx, pawn, force, reason);
    if (reason) *reason = 0;  // 0 = plain refusal (1 = slots full, 2 = partner's mark); no extra feedback
    return 0;
}

// Retribution trackers (vtable slots only; they always run the vanilla function).
using InitFn = void(__fastcall*)(void*, void*, void*, void*);
using RetriStartFn = void(__fastcall*)(void*, void*, int, DWORD);
using RetriStopFn = void(__fastcall*)(void*, void*);
const DWORD FN_Init = scc::VA(0x00775405, 0x00775759), FN_RetriStart = scc::VA(0x0077524E, 0x007755A2),
            FN_RetriStop = scc::VA(0x00775D72, 0x007760C6);

void __fastcall Track_Init(void* self, void* edx, void* controller, void* pawn) {
    SetRetribution(self, false, "manager re-initialised");
    reinterpret_cast<InitFn>(FN_Init)(self, edx, controller, pawn);
}
void __fastcall Track_RetriStart(void* self, void* edx, int rage, DWORD duration) {
    reinterpret_cast<RetriStartFn>(FN_RetriStart)(self, edx, rage, duration);
    SetRetribution(self, true, nullptr);
}
void __fastcall Track_RetriStop(void* self, void* edx) {
    SetRetribution(self, false, "stopped");
    reinterpret_cast<RetriStopFn>(FN_RetriStop)(self, edx);
}

// Leftover marks: marks made while Mark & Execute was allowed (an exempt sequence, or DisableMarkExecute=0
// before a reload) can be neither executed nor removed once it is blocked. The manager's Tick (slot +0x6C,
// 0x776167, thiscall(float dt), ret 4; called from the controller tick 0x575B97, so at the same sim point on
// both co-op PCs) clears them with ClearAllMarks (0x7759DD, thiscall, no args; also slot +0x110) when the
// manager is blocked even for scripted marks. Retribution's own Stop already clears them.
const DWORD FN_Tick = scc::VA(0x00776167, 0x007764BB), FN_ClearAllMarks = scc::VA(0x007759DD, 0x00775D31);
constexpr DWORD MM_MarkCount = 0x30;
bool g_tickOn = false;
using TickFn = void(__fastcall*)(void*, void*, float);

void __fastcall Track_Tick(void* self, void* edx, float dt) {
    if (g_disableOn && self) {
        int n = 0;
        __try {
            n = *reinterpret_cast<int*>(static_cast<BYTE*>(self) + MM_MarkCount);
        } __except (EXCEPTION_EXECUTE_HANDLER) {
        }
        if (n > 0 && !Allowed(self, true)) {
            Log("Mark & Execute blocked: %d leftover mark(s) cleared (manager %p)", n, self);
            reinterpret_cast<void(__fastcall*)(void*, void*)>(FN_ClearAllMarks)(self, nullptr);
        }
    }
    reinterpret_cast<TickFn>(FN_Tick)(self, edx, dt);
}

// HUD mark counters (the chevrons above the weapon panel). FlashHudMarkerManager polls MaxMarks
// (+0x78) every tick (0xD97E96) and, when it changes, rebuilds the counters (0xD9771A: hides all nine
// HudMarkCounter clips, then shows 1..MaxMarks). Its other users of the count (0xD980F7) are in the
// same code range. Returning 0 to those callers only, while Mark & Execute is blocked, removes the
// chevrons; they come back on their own when a sequence or retribution allows M&E. Every other caller
// (CanMark's free-slot check, script jobs) still gets the real value. The vanilla function 0x49B211 is
// shared with the UEMarkManager vtable, so only the slot is changed, never the entry.
const DWORD FN_MaxMarks = scc::VA(0x0049B211, 0x0049B5CC);
bool g_hideCounters = true;
bool g_lastHidden = false;  // for logging transitions
using MaxMarksFn = int(__fastcall*)(void*, void*);

int __fastcall Gate_MaxMarks(void* self, void* edx) {
    if (g_hideCounters && FromHud(_ReturnAddress())) {
        bool hide = !Allowed(self, false, false);
        if (hide != g_lastHidden) {
            g_lastHidden = hide;
            Log(hide ? "HUD mark counters hidden" : "HUD mark counters shown (Mark & Execute allowed)");
        }
        if (hide) return 0;
    }
    return reinterpret_cast<MaxMarksFn>(FN_MaxMarks)(self, edx);
}

struct SlotHook {
    const char* name;
    DWORD slot, fn;
    const char* sig;
    void* hook;
    bool* on;  // nullptr = with the retribution exemption
};
SlotHook g_slotHooks[] = {
    {"Init", 0x068, FN_Init, "8B 44 24 04 56 8B F1 8B 4C 24 0C 89 8E B8 00 00 00", (void*)&Track_Init, nullptr},
    {"StartRetribution", 0x100, FN_RetriStart, "53 56 57 33 FF 39 7C 24 10 8B", (void*)&Track_RetriStart, nullptr},
    {"StopRetribution", 0x104, FN_RetriStop, ByBuild("F3 0F 10 05 50 91 00 01 56 8B", "F3 0F 10 05 98 91 00 01 56 8B"),
     (void*)&Track_RetriStop, nullptr},
    {"MaxMarks (HUD counters)", 0x078, FN_MaxMarks, "8B 41 40 03 41 3C C3", (void*)&Gate_MaxMarks, &g_hideCounters},
    {"Tick (leftover marks)", 0x06C, FN_Tick, "55 8B EC 83 EC 14 53 56 8B D9 F6 43 54 01", (void*)&Track_Tick, &g_tickOn},
};

struct Patch {
    const char* name;
    DWORD slot;        // offset in the vtable
    DWORD fn;          // vanilla function
    const char* sig;   // vanilla entry bytes, checked at start-up
    size_t prologue;   // whole instructions (>= 5 bytes, no relative branches) copied into the trampoline
    void* gate;
    BYTE jmp[5];       // jmp gate, written over the vanilla entry
};

// The entry bytes (and so the prologues) are the same on both builds.
Patch g_patches[P_COUNT] = {
    {"FindMarkTarget", 0x070, scc::VA(0x007763A0, 0x007766F4), "55 8B EC 83 E4 F0 81 EC", 6, (void*)&Gate_FindMarkTarget},
    {"TryMark", 0x074, scc::VA(0x007742AD, 0x00774601), "53 55 56 8B F1 33 ED F6 86 CC 00 00 00 08", 5, (void*)&Gate_TryMark},
    {"CanExecute", 0x0A0, scc::VA(0x0077422A, 0x0077457E), "F6 81 C0 00 00 00 20 75 07 33 C0 39 41 5C", 7, (void*)&Gate_CanExecute},
    {"IsExecuteAvailable", 0x0B0, scc::VA(0x0077423E, 0x00774592), "56 8B F1 57 8D BE B8 00 00 00 8B 0F E8", 10,
     (void*)&Gate_IsExecuteAvailable},
    {"Execute", 0x0C4, scc::VA(0x007777BA, 0x00777B0E), "55 8B EC 83 EC 24 56 8B F1 8B 06 FF 90 CC 00 00 00", 6, (void*)&Gate_Execute},
    {"AddMark", 0x128, scc::VA(0x00777252, 0x007775A6), "55 8B EC 83 EC 0C 53 8B 5D 08 56 8B F1 8B 06 57", 6, (void*)&Gate_AddMark},
    {"CanMark", 0x12C, scc::VA(0x007747C0, 0x00774B14), "55 8B EC 53 56 57 8B 7D 10 85 FF 8B F1 74 03 83 27 00", 5, (void*)&Gate_CanMark},
};

DWORD* Slot(const Patch& p) { return reinterpret_cast<DWORD*>(VT_PLMarkManager + p.slot); }

bool BuildPatches() {
    for (int i = 0; i < P_COUNT; ++i) {
        Patch& p = g_patches[i];
        BYTE vanilla[64];
        ParseHex(p.sig, vanilla, sizeof(vanilla));
        g_orig[i] = MakeTrampoline(p.fn, vanilla, p.prologue);  // from the known bytes, not from memory
        if (!g_orig[i]) return false;
        p.jmp[0] = 0xE9;
        *reinterpret_cast<DWORD*>(p.jmp + 1) = reinterpret_cast<DWORD>(p.gate) - (p.fn + 5);
    }
    return true;
}

bool g_slotHooksOn = false;

// Puts every slot and entry back to this plugin's version. Returns how many had to be rewritten.
int Enforce(bool initial) {
    int fixed = 0;
    for (SlotHook& h : g_slotHooks) {
        if (!(h.on ? *h.on : g_slotHooksOn)) continue;
        {
            DWORD* slot = reinterpret_cast<DWORD*>(VT_PLMarkManager + h.slot);
            DWORD want = reinterpret_cast<DWORD>(h.hook), have = *slot;
            if (have != want && Write(reinterpret_cast<DWORD>(slot), &want, 4, false)) {
                ++fixed;
                if (!initial)
                    Log("%s: vtable slot +0x%03lX had been changed to %08lX by something else; restored", h.name,
                        h.slot, have);
            }
        }
    }
    for (Patch& p : g_patches) {
        DWORD want = reinterpret_cast<DWORD>(p.gate);
        DWORD have = *Slot(p);
        if (have != want && Write(reinterpret_cast<DWORD>(Slot(p)), &want, 4, false)) {
            ++fixed;
            if (!initial)
                Log("%s: vtable slot +0x%03lX had been changed to %08lX by something else; restored", p.name, p.slot,
                    have);
        }
        if (memcmp(reinterpret_cast<void*>(p.fn), p.jmp, 5)) {
            BYTE b0 = *reinterpret_cast<BYTE*>(p.fn);
            if (Write(p.fn, p.jmp, 5, true)) {
                ++fixed;
                if (!initial)
                    Log("%s: entry %08lX had been changed (first byte %02X) by something else; restored", p.name,
                        p.fn, b0);
                else if (b0 == 0xE9)
                    Log("%s: entry %08lX was already hooked by another plugin (jmp); overridden", p.name, p.fn);
            }
        }
    }
    return fixed;
}

DWORD g_intervalMs = 250;

volatile bool g_running = true;

DWORD WINAPI Watchdog(LPVOID) {
    while (g_running) {
        Sleep(g_intervalMs);
        __try {
            Enforce(false);
        } __except (EXCEPTION_EXECUTE_HANDLER) {
        }
    }
    return 0;
}

bool CheckGame() {
    if (scc::GameBuild() == scc::BUILD_UNKNOWN) {
        Log("Not available on this Conviction_game.exe build (%s)", scc::BuildName(scc::GameBuild()));
        return false;
    }
    if (GetModuleHandleA(nullptr) != reinterpret_cast<HMODULE>(0x400000)) return false;
    // RTTI complete object locator just before the vtable -> type descriptor ".?AVUEPLMarkManager@@"
    __try {
        DWORD col = *reinterpret_cast<DWORD*>(VT_PLMarkManager - 4);
        const char* td = reinterpret_cast<const char*>(*reinterpret_cast<DWORD*>(col + 12) + 8);
        if (strcmp(td, ".?AVUEPLMarkManager@@")) return false;
    } __except (EXCEPTION_EXECUTE_HANDLER) {
        return false;
    }
    for (const Patch& p : g_patches) {
        DWORD have = *Slot(p);  // another mod may already have redirected it; it gets overridden
        if (!CheckBytes(p.fn, p.sig) && *reinterpret_cast<BYTE*>(p.fn) != 0xE9) {
            Log("%s: unexpected bytes at %08lX; unexpected build", p.name, p.fn);
            return false;
        }
        if (have != p.fn) Log("%s: vtable slot +0x%03lX already redirected to %08lX; overriding", p.name, p.slot, have);
    }
    return CheckBytes(FN_FNameCtor, "55 8D AC 24 6C FF FF FF 81 EC 14 01 00 00");
}

void ReadNames() {
    g_nNames = 0;
    char buf[2048];
    GetPrivateProfileStringA("MAIN", "AllowDuringSequences",
                             "SE190_NewFlashback,se200_Tuto_MarkAndExecute,BB03_MAE,se280_Spec_BeforeInterrogateReed",
                             buf, sizeof(buf), g_ini);
    char* ctx = nullptr;
    for (char* tok = strtok_s(buf, ",;", &ctx); tok && g_nNames < MAX_NAMES; tok = strtok_s(nullptr, ",;", &ctx)) {
        while (*tok == ' ' || *tok == '\t') ++tok;
        size_t n = strlen(tok);
        while (n && (tok[n - 1] == ' ' || tok[n - 1] == '\t')) tok[--n] = 0;
        if (!n) continue;
        strncpy_s(g_names[g_nNames], tok, _TRUNCATE);
        g_nameMode[g_nNames] = MODE_FULL;
        g_nameIds[g_nNames++] = 0;
    }
    // Washington Monument: the script marks the three spotters (PlayerMark with an Object). The
    // sequence never stops, so only those forced marks are let through, not player marking.
    if (GetPrivateProfileIntA("MAIN", "AllowSpotterMarks", 0, g_ini) && g_nNames < MAX_NAMES) {
        strcpy_s(g_names[g_nNames], "SpotterMark");
        g_nameMode[g_nNames] = MODE_SCRIPTMARKS;
        g_nameIds[g_nNames++] = 0;
    }
}

// Byte checks of the optional parts, done once: 0 not checked, 1 ok, -1 unexpected bytes (that part
// stays off for the session, whatever a reload reads from the INI).
int g_countersOk = 0;  // MaxMarks (HideMarkCounters)
int g_retriOk = 0;     // the retribution slot functions (AllowRetribution)

bool CountersOk() {
    if (!g_countersOk) {
        g_countersOk = CheckBytes(FN_MaxMarks, "8B 41 40 03 41 3C C3") ? 1 : -1;
        if (g_countersOk < 0)
            Log("MaxMarks: unexpected bytes at %08lX; HUD mark counters stay visible", FN_MaxMarks);
    }
    return g_countersOk > 0;
}

bool RetriOk() {
    if (!g_retriOk) {
        g_retriOk = 1;
        for (const SlotHook& h : g_slotHooks)
            if (!h.on && !CheckBytes(h.fn, h.sig)) {
                Log("%s: unexpected bytes at %08lX; retribution exemption off", h.name, h.fn);
                g_retriOk = -1;
                break;
            }
    }
    return g_retriOk > 0;
}

// Applies the settings that decide which optional parts run (start-up and ConvictionReload).
// Parts that fail their checks stay off for the session.
void ApplyOptions() {
    if (g_hideCounters && !CountersOk()) g_hideCounters = false;
    // The Tick wrapper stays on once written (it runs the vanilla Tick).
    if (!g_tickOn) {
        g_tickOn = CheckBytes(FN_Tick, "55 8B EC 83 EC 14 53 56 8B D9 F6 43 54 01");
        if (!g_tickOn) Log("Tick: unexpected bytes at %08lX; leftover marks are not cleared", FN_Tick);
    }
    // Once on, the retribution trackers stay hooked (they always run the vanilla function);
    // InRetribution reads AllowRetribution.
    if (g_allowRetribution && !g_slotHooksOn) {
        if (RetriOk()) g_slotHooksOn = true;
        else g_allowRetribution = false;
    }
    if (g_nNames && !InstallSeqHook()) {
        Log("Sequence hook failed; no story exemptions (scenes that need Mark & Execute will not progress)");
        g_nNames = 0;
    }
}

int g_activated = 0;  // 0 not tried, 1 patched, -1 unsupported build
bool g_watchdogStarted = false;

// Writes the patches once (the first time DisableMarkExecute is on).
void Activate() {
    if (g_activated) return;
    g_activated = -1;
    if (!CheckGame()) {
        Log("Unexpected Conviction_game.exe build; nothing patched");
        return;
    }
    if (!BuildPatches()) {
        Log("Could not allocate trampolines; nothing patched");
        return;
    }
    g_activated = 1;
    g_levelOk = CheckBytes(FN_LevelInfo, ByBuild("E8 69 0F 01 00 85 C0 74 07 8B 80 B8 11 00 00 C3",
                                                 "E8 65 0F 01 00 85 C0 74 07 8B 80 B8 11 00 00 C3"));
    if (!g_levelOk) Log("GetEchelonLevelInfo has unexpected bytes; the sequence scan runs on every check");
    ApplyOptions();
    int n = Enforce(true);
    Log("Mark & Execute disabled: %d slot/entry patch(es) written", n);
    if (g_intervalMs) {
        if (CreateThread(nullptr, 0, Watchdog, nullptr, 0, nullptr)) g_watchdogStarted = true;
        else Log("Watchdog thread failed to start");
    }
}

void ReadSettings(bool* on) {
    *on = GetPrivateProfileIntA("MAIN", "DisableMarkExecute", 1, g_ini) != 0;
    ReadNames();
    bool retri = GetPrivateProfileIntA("MAIN", "AllowRetribution", 1, g_ini) != 0;
    bool hide = GetPrivateProfileIntA("MAIN", "HideMarkCounters", 1, g_ini) != 0;
    // Once patched (the watchdog may be running), a part whose check failed is never switched on:
    // the watchdog would otherwise write its slot within WatchdogMs. Before that, Activate checks.
    if (g_activated > 0) {
        if (hide && !CountersOk()) hide = false;
        if (retri && !g_slotHooksOn && !RetriOk()) retri = false;
    }
    g_allowRetribution = retri;
    g_hideCounters = hide;
}

void LogSettings(const char* what, bool on) {
    Log("%s (DisableMarkExecute=%d, AllowRetribution=%d, HideMarkCounters=%d, WatchdogMs=%lu, %d exempt sequence(s))",
        what, on, g_allowRetribution, g_hideCounters, g_intervalMs, g_nNames);
    for (int i = 0; i < g_nNames; ++i)
        Log("  exempt: %s (%s)", g_names[i], g_nameMode[i] == MODE_FULL ? "full Mark & Execute" : "scripted marks only");
}

}  // namespace

BOOL APIENTRY DllMain(HMODULE mod, DWORD reason, LPVOID) {
    if (reason != DLL_PROCESS_ATTACH) return TRUE;
    DisableThreadLibraryCalls(mod);
    if (!scc::IsGameProcess()) return TRUE;
    char path[MAX_PATH];
    GetModuleFileNameA(mod, path, MAX_PATH);
    strcpy_s(g_dir, path);
    char* s = strrchr(g_dir, '\\');
    if (s) *s = 0;
    snprintf(g_ini, sizeof(g_ini), "%s\\ConvictionNoMarkExecute.ini", g_dir);

    int iv = GetPrivateProfileIntA("MAIN", "WatchdogMs", 250, g_ini);
    g_intervalMs = iv <= 0 ? 0 : iv < 10 ? 10 : (DWORD)iv;  // 0 = no watchdog
    if (GetPrivateProfileIntA("MAIN", "Log", 1, g_ini)) {
        g_log = OpenLog(g_dir, "ConvictionNoMarkExecute");
    }
    bool on;
    ReadSettings(&on);
    LogSettings("ConvictionNoMarkExecute loaded", on);
    Log("Game build: %s", scc::BuildName(scc::GameBuild()));
    if (on) Activate();
    return TRUE;
}

// Re-reads this mod's INI and applies every setting that can change while the game runs.
// Called by Conviction.Sync on the game thread, outside a running co-op match. Returns 1.
// WatchdogMs and Log are start-up only.
extern "C" __declspec(dllexport) int __cdecl ConvictionReload() {
    if (!g_ini[0]) return 1;
    bool on;
    ReadSettings(&on);
    // Exempt sequence indices may have changed: forget the tracked ones (the scan finds active ones again).
    g_nTracked = 0;
    g_lastState = -1;
    g_lastScan = -1.0f;
    LogSettings("Settings reloaded (Conviction.Sync)", on);
    g_disableOn = on;
    if (!on) {
        if (g_activated > 0) Log("DisableMarkExecute=0: the gates now always run the vanilla code");
        return 1;
    }
    if (!g_activated) {
        Activate();
        return 1;
    }
    if (g_activated < 0) return 1;
    ApplyOptions();
    // With a watchdog running it writes any newly needed slot within WatchdogMs (writing here as
    // well could race its VirtualProtect calls); without one, write now.
    if (!g_watchdogStarted) Enforce(true);
    return 1;
}
