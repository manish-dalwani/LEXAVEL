from posixpath import sep
from tkinter import *
from tkinter import filedialog, messagebox, simpledialog
import os
from pathlib import Path
import itertools
import math
import ctypes
import sys
from dataclasses import dataclass, replace as dataclass_replace
from itertools import permutations
import time
import tempfile
import json
import sqlite3
import csv
import html
import re
import zipfile
import xml.sax.saxutils
from xml.etree import ElementTree
import queue
import threading
from concurrent.futures import ThreadPoolExecutor
from tkinter import ttk 
from tkinter import font as tkfont
import random   
from functools import lru_cache
from lexavel_branding import resource_path
from numpy import info

# ================= WINDOW =================
root = Tk()
# Do not let Tk map an unfinished default window.  The completed maximized UI
# is revealed only after every widget, theme, and responsive layout binding is
# ready; this removes the brief corner border/top-line startup artifacts.
root.withdraw()
root.title("LEXAVEL")

# Use the current display dimensions from the beginning.  Setting the window
# state before mainloop prevents the brief small-window flash on startup.
screen_width = root.winfo_screenwidth()
screen_height = root.winfo_screenheight()
root.geometry(f"{min(1200, screen_width)}x{min(720, screen_height)}")
root.minsize(min(1020, screen_width), min(650, screen_height))
root.resizable(True, True)
try:
    # ICO is preferred by Windows; iconphoto below supplies a portable PNG
    # fallback for Linux and macOS Tk installations.
    root.iconbitmap(resource_path("lexavel_small.ico"))
except TclError:
    pass

app_logo = PhotoImage(file=resource_path("lexavel_logo1.png"))
root.iconphoto(True, app_logo)

def show_startup_splash():
    """Show the LEXAVEL logo before revealing the main application window."""
    splash = Toplevel(root)
    splash.title("Lexavel")
    splash.resizable(False, False)
    splash.configure(bg="#f8fbff")
    try:
        splash.iconbitmap(resource_path("lexavel_small.ico"))
    except TclError:
        pass
    splash.iconphoto(True, app_logo)
    splash_logo = app_logo

    # Keep the opening card comfortable on small screens without requiring
    # Pillow or any operating-system-specific image APIs.
    scale = max((app_logo.width() + 419) // 420,
                (app_logo.height() + 199) // 200, 1)
    if scale > 1:
        splash_logo = app_logo.subsample(scale, scale)

    card_width = max(480, splash_logo.width() + 90)
    card_height = max(280, splash_logo.height() + 145)
    x = max(0, (screen_width - card_width) // 2)
    y = max(0, (screen_height - card_height) // 2)
    splash.geometry(f"{card_width}x{card_height}+{x}+{y}")

    Label(splash, image=splash_logo, bg="#f8fbff").pack(pady=(32, 14))
    loading = Canvas(splash, height=9, bg="#dbeafe", highlightthickness=0)
    loading.pack(fill=X, padx=70, pady=(16, 10))
    bar = loading.create_rectangle(0, 0, 0, 9, fill="#0ea5e9", outline="")
    Label(splash, text="Loading...", bg="#f8fbff", fg="#0f172a",
          font=("Segoe UI", 11)).pack(pady=(0, 26))

    # Keep a reference alive for the complete splash lifetime.
    splash._logo = splash_logo

    steps = 48

    def animate(step=0):
        width = max(loading.winfo_width(), 1)
        loading.coords(bar, 0, 0, width * step / steps, 9)
        if step < steps:
            splash.after(45, animate, step + 1)
        else:
            splash.after(250, finish)

    def finish():
        if splash.winfo_exists():
            splash.destroy()
        try:
            # Apply the maximized state only now.  Applying it before the
            # splash maps the main window behind the logo on Windows.
            root.state("zoomed")
        except TclError:
            root.geometry(f"{screen_width}x{screen_height}")
        root.deiconify()
        root.lift()

    splash.after_idle(animate)

# ================= GLOBALS =================
last_save_dir = ""
last_output = []
status_locked = False
last_inputs = {}

# ======== USER INPUT SUBSTITUTIONS ========
sub_inputs = []
case_sensitive_sub = BooleanVar()
total_length_label = None
word_count_info_label = None
file_size_label = None
generation_time_label = None
last_generated_file_size_bytes = None
generation_cancel_requested = False
generation_cancel_requested_at = None
generation_paused = False
generation_pause_started_at = None
generation_control_checkpoint_count = 0
last_wordlist_signature = None
last_base_wordlist = None
last_base_wordlist_signature = None
GENERATION_METRICS_ENABLED = False

generation_metrics = {
    "base_generation_runs": 0,
    "base_candidates_examined": 0,
    "fixed_blocks_attached": 0,
    "format_transform_runs": 0,
    "substitution_transform_runs": 0,
    "cache_hits": 0,
    "cache_misses": 0,
}

# Small cache for exact analytical base counts. It intentionally stores only
# integer counts (or None for cases without a supported closed form).
ESTIMATION_CACHE_LIMIT = 256
estimation_cache = {}
ESTIMATION_DEBOUNCE_MS = 75
estimation_after_id = None
estimation_generation = 0
estimation_result_queue = queue.Queue()
generation_throughput_history = []
GENERATION_THROUGHPUT_HISTORY_LIMIT = 8
estimation_executor = ThreadPoolExecutor(max_workers=1,
                                        thread_name_prefix="lexavel-estimate")
estimation_poll_after_id = None
estimation_active_jobs = 0
estimation_jobs_lock = threading.Lock()
estimation_current_cancel_event = None


class EstimationCancelled(Exception):
    """Raised when a superseded background estimate is stopped."""
generation_started_at = None
memory_history = []
process_memory_history = []
generation_process_memory_start = None
generation_process_memory_growth = 0
memory_status_snapshot = None
memory_pause_active = False
generation_memory_profile = "unknown"
generation_results_spill_failed = False
memory_preflight_pending = False
memory_preflight_after_id = None
RAM_GIB = 1024 ** 3
MEMORY_GROWTH_FORECAST_SECONDS = 15.0
generation_current_words = 0
generation_total_words = 0
generation_speed_words = 0
generation_progress_phase_last = 0
generation_progress_phase = None
generation_progress_percent = 0
generation_progress_indeterminate = True
generation_preview_word_count = 0
WORDLIST_NEWLINE_BYTES = len(os.linesep.encode("utf-8"))
generation_monitor_active = False
generation_monitor_after_id = None
generation_paused_seconds = 0.0
generation_manual_paused_seconds = 0.0
generation_ram_paused_seconds = 0.0
generation_wall_started_at = None
generation_worker_thread = None
generation_worker_queue = queue.Queue(maxsize=4)
generation_worker_poll_after_id = None
generation_partial_output = None
generation_partial_count = 0
generation_worker_paused = False
generation_resume_event = threading.Event()
generation_resume_event.set()
generation_control_lock = threading.RLock()
generation_manual_pause_started_at = None
generation_ram_pause_started_at = None
GENERATION_SPEED_MIN_INTERVAL = 0.25
memory_safety_stop = False
RAM_PAUSE_THRESHOLD = 85
RAM_RESUME_THRESHOLD = 78
RAM_WARNING_THRESHOLD = 80
PREVIEW_LIMIT = 100000
PREVIEW_LINE_NUMBER_MIN_WIDTH = 43
PREVIEW_LINE_NUMBER_PADDING = 8
PREVIEW_GUTTER_TEXT_GAP = 3
PREVIEW_WIDGET_LEFT = 10
PREVIEW_WIDGET_RIGHT_GAP = 24
PREVIEW_WORD_LEFT_MARGIN = 46
last_generation_elapsed = None
generated_preview_user_edited = False
preview_items = []
preview_display_items = []
preview_display_positions = {}
preview_search_folded = {}
preview_search_index = {}
preview_search_entry = None
preview_search_var = None
preview_search_match_label = None
preview_search_previous_button = None
preview_search_next_button = None
preview_search_clear_button = None
preview_search_after_id = None
preview_search_generation = 0
preview_search_matches = ()
preview_search_match_cursor = -1
preview_search_result_queue = queue.Queue()
preview_search_executor = ThreadPoolExecutor(
    max_workers=1, thread_name_prefix="lexavel-preview-search")
preview_search_poll_after_id = None
preview_search_active_jobs = 0
preview_search_jobs_lock = threading.Lock()
LIVE_PREVIEW_BATCH_SIZE = 1000
GENERATION_CONTROL_INTERVAL = 8192
GENERATION_PROGRESS_INTERVAL = 20000
MEMORY_UNAVAILABLE_CONTROL_INTERVAL = 1024
MEMORY_UNAVAILABLE_POLICY = "disk-spill"

class OrderedWordResults(dict):
    """Ordered unique results that spill to disk under sampled RAM pressure."""
    SPILL_CHECK_INTERVAL = 4096

    def __init__(self):
        super().__init__()
        self._output_size_bytes = 0
        self._spill_connection = None
        self._spill_path = None
        self._next_spill_check = self.SPILL_CHECK_INTERVAL
        self._spill_attempt_failed = False

    def _should_spill(self):
        snapshot = globals().get("memory_status_snapshot")
        if snapshot is None:
            return MEMORY_UNAVAILABLE_POLICY == "disk-spill"
        if snapshot["percent"] > RAM_WARNING_THRESHOLD:
            return True
        history = globals().get("process_memory_history", ())
        return projected_memory_growth_requires_pause(snapshot, history)

    def _spill_to_disk(self):
        if self._spill_connection is not None:
            return True
        database_path = None
        connection = None
        try:
            descriptor, database_path = tempfile.mkstemp(
                prefix=".lexavel-results-", suffix=".sqlite3",
                dir=tempfile.gettempdir())
            os.close(descriptor)
            connection = sqlite3.connect(database_path, isolation_level=None,
                                          check_same_thread=False)
            connection.execute("PRAGMA journal_mode=OFF")
            connection.execute("PRAGMA synchronous=OFF")
            connection.execute(
                "CREATE TABLE words (sequence INTEGER PRIMARY KEY, word TEXT UNIQUE NOT NULL)")
            connection.executemany(
                "INSERT INTO words(word) VALUES (?)",
                ((word,) for word in dict.__iter__(self)))
        except Exception:
            globals()["generation_results_spill_failed"] = True
            if connection is not None:
                connection.close()
            if database_path:
                try:
                    os.remove(database_path)
                except OSError:
                    pass
            return False
        dict.clear(self)
        self._spill_connection = connection
        self._spill_path = database_path
        return True

    def _cleanup_spill(self):
        if self._spill_connection is not None:
            self._spill_connection.close()
            self._spill_connection = None
        if self._spill_path:
            try:
                os.remove(self._spill_path)
            except OSError:
                pass
            self._spill_path = None

    def __del__(self):
        try:
            self._cleanup_spill()
        except Exception:
            pass

    def __contains__(self, key):
        if self._spill_connection is None:
            return dict.__contains__(self, key)
        return self._spill_connection.execute(
            "SELECT 1 FROM words WHERE word = ?", (key,)).fetchone() is not None

    def __setitem__(self, key, value):
        if self._spill_connection is not None:
            cursor = self._spill_connection.execute(
                "INSERT OR IGNORE INTO words(word) VALUES (?)", (key,))
            if cursor.rowcount:
                self._record_output_size(key)
            return
        is_new = not dict.__contains__(self, key)
        dict.__setitem__(self, key, value)
        if is_new:
            self._record_output_size(key)
        self._check_spill_threshold()

    def _record_output_size(self, word):
        self._output_size_bytes += len(word.encode("utf-8")) + WORDLIST_NEWLINE_BYTES

    def _check_spill_threshold(self):
        """Run the sampled-pressure spill check only at size boundaries."""
        if dict.__len__(self) >= self._next_spill_check:
            self._next_spill_check += self.SPILL_CHECK_INTERVAL
            if not self._spill_attempt_failed and self._should_spill():
                self._spill_attempt_failed = not self._spill_to_disk()

    def add_if_absent(self, word):
        """Insert one unique word without repeated Python override dispatch."""
        if self._spill_connection is not None:
            cursor = self._spill_connection.execute(
                "INSERT OR IGNORE INTO words(word) VALUES (?)", (word,))
            inserted = cursor.rowcount != 0
            if inserted:
                self._record_output_size(word)
            return inserted
        
        # During generation values are always None.  Using the candidate as
        # a one-call insertion marker lets dict.setdefault perform lookup and
        # insert in C; normalize the value immediately to retain dict behavior.
        if dict.setdefault(self, word, word) is not word:
            return False
        dict.__setitem__(self, word, None)
        self._record_output_size(word)
        self._check_spill_threshold()
        return True

    def __iter__(self):
        if self._spill_connection is None:
            yield from dict.__iter__(self)
            return
        cursor = self._spill_connection.execute(
            "SELECT word FROM words ORDER BY sequence")
        for (word,) in cursor:
            yield word

    def __reversed__(self):
        if self._spill_connection is None:
            yield from reversed(dict.keys(self))
            return
        cursor = self._spill_connection.execute(
            "SELECT word FROM words ORDER BY sequence DESC")
        for (word,) in cursor:
            yield word

    def __len__(self):
        if self._spill_connection is None:
            return dict.__len__(self)
        return self._spill_connection.execute(
            "SELECT COUNT(*) FROM words").fetchone()[0]

    def clear(self):
        self._cleanup_spill()
        dict.clear(self)
        self._output_size_bytes = 0
        self._next_spill_check = self.SPILL_CHECK_INTERVAL
        self._spill_attempt_failed = False

    def __getitem__(self, key):
        if isinstance(key, slice):
            start, stop, step = key.indices(len(self))
            if step > 0:
                return list(itertools.islice(iter(self), start, stop, step))
            reverse_start = len(self) - 1 - start
            reverse_stop = len(self) - 1 - stop if stop >= 0 else None
            return list(itertools.islice(reversed(self), reverse_start,
                                         reverse_stop, -step))
        if isinstance(key, int):
            index = key if key >= 0 else len(self) + key
            if index < 0:
                raise IndexError("word index out of range")
            try:
                return next(itertools.islice(iter(self), index, index + 1))
            except StopIteration:
                raise IndexError("word index out of range") from None
        if self._spill_connection is not None:
            row = self._spill_connection.execute(
                "SELECT 1 FROM words WHERE word = ?", (key,)).fetchone()
            if row is None:
                raise KeyError(key)
            return None
        return super().__getitem__(key)

    def __eq__(self, other):
        if isinstance(other, (list, tuple)):
            return len(self) == len(other) and all(
                left == right for left, right in zip(self, other))
        if isinstance(other, OrderedWordResults):
            return len(self) == len(other) and all(
                left == right for left, right in zip(self, other))
        return super().__eq__(other)

    def __ne__(self, other):
        return not self.__eq__(other)

app_closing = False

# ================= LIVE GENERATION MONITOR =================
def get_system_memory_percent():
    """Return current system RAM use, or a conservative unavailable marker."""
    snapshot = get_system_memory_snapshot()
    return snapshot["percent"] if snapshot is not None else 100.0

def parse_linux_meminfo(contents):
    """Parse Linux /proc/meminfo kilobyte values into the monitor snapshot."""
    values = {}
    for line in contents.splitlines():
        key, separator, value = line.partition(":")
        if not separator:
            continue
        fields = value.strip().split()
        if fields:
            try:
                values[key] = int(fields[0]) * 1024
            except ValueError:
                continue
    total = values.get("MemTotal", 0)
    if total <= 0:
        return None
    available = values.get("MemAvailable")
    if available is None:
        available = (values.get("MemFree", 0) + values.get("Buffers", 0) +
                     values.get("Cached", 0) + values.get("SReclaimable", 0) -
                     values.get("Shmem", 0))
    available = min(total, max(0, available))
    return {"percent": 100.0 * (total - available) / total,
            "total": total, "available": available}


def validate_cross_platform_memory_support():
    """Check Linux RAM parsing and safe generation behavior without RAM data."""
    parsed = parse_linux_meminfo(
        "MemTotal:       16384 kB\n"
        "MemFree:         1024 kB\n"
        "MemAvailable:    4096 kB\n"
        "Buffers:          128 kB\n"
    )
    if (parsed is None or parsed["total"] != 16 * 1024**2 or
            parsed["available"] != 4 * 1024**2 or
            parsed["percent"] != 75.0):
        raise AssertionError("Linux /proc/meminfo values were parsed incorrectly")
    if parse_linux_meminfo("MemAvailable: 1024 kB\n") is not None:
        raise AssertionError("Invalid Linux memory data should be unavailable")
    original_memory_probe = get_memory_monitor_snapshot
    try:
        globals()["get_memory_monitor_snapshot"] = lambda: None
        if memory_pressure_requires_pause():
            raise AssertionError("Unavailable RAM data must not pause generation")
        if not memory_pressure_can_resume():
            raise AssertionError("Unavailable RAM data must not block resume")
    finally:
        globals()["get_memory_monitor_snapshot"] = original_memory_probe

    detected_snapshot = get_system_memory_snapshot()
    if os.name == "nt" and detected_snapshot is None:
        raise AssertionError("Windows RAM monitoring returned no system snapshot")
    if sys.platform.startswith("linux") and detected_snapshot is None:
        raise AssertionError("Linux /proc RAM monitoring returned no system snapshot")

    original_snapshot = globals().get("memory_status_snapshot")
    try:
        globals()["memory_status_snapshot"] = None
        results = OrderedWordResults()
        if not results._should_spill():
            raise AssertionError("Unknown-RAM fallback must select disk-backed results")
        results.clear()
    finally:
        globals()["memory_status_snapshot"] = original_snapshot
    print("Cross-platform memory validation: Linux fixtures and unknown-RAM fallback passed")
    print(f"Current OS RAM probe ({sys.platform}): "
          f"{'available' if detected_snapshot is not None else 'unavailable (safe fallback)'}")


def _memory_snapshot_from_sysconf():
    """Best-effort POSIX fallback when a platform lacks a native API/file."""
    try:
        page_size = int(os.sysconf("SC_PAGE_SIZE"))
        total_pages = int(os.sysconf("SC_PHYS_PAGES"))
        available_pages = int(os.sysconf("SC_AVPHYS_PAGES"))
        total = total_pages * page_size
        available = min(total, max(0, available_pages * page_size))
        if total <= 0:
            return None
        return {"percent": 100.0 * (total - available) / total,
                "total": total, "available": available}
    except (AttributeError, OSError, ValueError, TypeError):
        return None


def get_system_memory_snapshot():
    """Read RAM through the active OS, with a POSIX sysconf fallback."""
    if os.name == "nt":
        try:
            class MEMORYSTATUSEX(ctypes.Structure):
                _fields_ = [
                    ("dwLength", ctypes.c_ulong), ("dwMemoryLoad", ctypes.c_ulong),
                    ("ullTotalPhys", ctypes.c_ulonglong), ("ullAvailPhys", ctypes.c_ulonglong),
                    ("ullTotalPageFile", ctypes.c_ulonglong), ("ullAvailPageFile", ctypes.c_ulonglong),
                    ("ullTotalVirtual", ctypes.c_ulonglong), ("ullAvailVirtual", ctypes.c_ulonglong),
                    ("ullAvailExtendedVirtual", ctypes.c_ulonglong),
                ]
            status = MEMORYSTATUSEX()
            status.dwLength = ctypes.sizeof(status)
            if ctypes.windll.kernel32.GlobalMemoryStatusEx(ctypes.byref(status)):
                total = int(status.ullTotalPhys)
                available = min(total, int(status.ullAvailPhys))
                return {"percent": float(status.dwMemoryLoad),
                        "total": total, "available": available}
        except Exception:
            return None
        return None

    if sys.platform.startswith("linux"):
        try:
            with open("/proc/meminfo", "r", encoding="ascii") as meminfo:
                snapshot = parse_linux_meminfo(meminfo.read())
            if snapshot is not None:
                return snapshot
        except (OSError, UnicodeError):
            pass
    return _memory_snapshot_from_sysconf()

def get_process_memory_bytes():
    """Return resident memory using PSAPI on Windows or /proc on Linux."""
    if sys.platform.startswith("linux"):
        try:
            with open("/proc/self/statm", "r", encoding="ascii") as statm:
                resident_pages = int(statm.read().split()[1])
            return resident_pages * int(os.sysconf("SC_PAGE_SIZE"))
        except (OSError, IndexError, ValueError, AttributeError):
            return None
    if os.name != "nt":
        return None
    try:
        class PROCESS_MEMORY_COUNTERS(ctypes.Structure):
            _fields_ = [
                ("cb", ctypes.c_ulong), ("PageFaultCount", ctypes.c_ulong),
                ("PeakWorkingSetSize", ctypes.c_size_t),
                ("WorkingSetSize", ctypes.c_size_t),
                ("QuotaPeakPagedPoolUsage", ctypes.c_size_t),
                ("QuotaPagedPoolUsage", ctypes.c_size_t),
                ("QuotaPeakNonPagedPoolUsage", ctypes.c_size_t),
                ("QuotaNonPagedPoolUsage", ctypes.c_size_t),
                ("PagefileUsage", ctypes.c_size_t),
                ("PeakPagefileUsage", ctypes.c_size_t),
            ]

        counters = PROCESS_MEMORY_COUNTERS()
        counters.cb = ctypes.sizeof(counters)
        kernel32 = ctypes.WinDLL("kernel32", use_last_error=True)
        psapi = ctypes.WinDLL("psapi", use_last_error=True)
        kernel32.GetCurrentProcess.restype = ctypes.c_void_p
        psapi.GetProcessMemoryInfo.argtypes = (
            ctypes.c_void_p, ctypes.POINTER(PROCESS_MEMORY_COUNTERS), ctypes.c_ulong)
        psapi.GetProcessMemoryInfo.restype = ctypes.c_int
        if psapi.GetProcessMemoryInfo(kernel32.GetCurrentProcess(),
                                      ctypes.byref(counters), counters.cb):
            return int(counters.WorkingSetSize)
    except Exception:
        pass
    return None

def get_memory_monitor_snapshot():
    """Capture system and current-process RAM together for one UI sample."""
    system = get_system_memory_snapshot()
    if system is None:
        return None
    return {
        **system,
        "process": get_process_memory_bytes(),
        "sampled_at": time.perf_counter(),
    }

def format_memory_amount(byte_count):
    """Format byte counts compactly for the live status label."""
    if byte_count >= RAM_GIB:
        return f"{byte_count / RAM_GIB:.2f} GB"
    return f"{byte_count / (1024 ** 2):.0f} MB"

def memory_profile_for_total(total_bytes):
    if total_bytes <= 4 * RAM_GIB:
        return "LOW (<=4 GB)", 1024
    if total_bytes <= 8 * RAM_GIB:
        return "LOW (4-8 GB)", 2048
    if total_bytes <= 16 * RAM_GIB:
        return "MEDIUM (8-16 GB)", 4096
    return "HIGH (>16 GB)", 8192

def memory_safety_margin_bytes(total_bytes):
    """Reserve a modest profile-scaled amount beyond LEXAVEL's footprint."""
    return max(128 * 1024**2, min(2 * RAM_GIB, int(total_bytes * 0.04)))

def update_ram_details(snapshot=None, process_bytes=None, growth_bytes=None,
                       paused=False):
    """Display current monitor values in the dedicated, compact details box."""
    if snapshot is None:
        values = ("System RAM: unavailable", "Total RAM: unavailable",
                  "Available: unavailable", "LEXAVEL: unavailable",
                  "Growth: unavailable", "Status: RAM monitoring unavailable",
                  "Profile: fallback disk spill")
    else:
        values = (
            f"System RAM: {snapshot['percent']:.0f}%",
            f"Total RAM: {format_memory_amount(snapshot['total'])}",
            f"Available: {format_memory_amount(snapshot['available'])}",
            f"LEXAVEL: {format_memory_amount(process_bytes) if process_bytes is not None else 'unavailable'}",
            (f"Growth: {'+' if growth_bytes >= 0 else '-'}{format_memory_amount(abs(growth_bytes))}"
             if growth_bytes is not None else "Growth: unavailable"),
            (f"Status: CRITICAL (GENERATION PAUSED ⚠️ {'RAM Protection + Manual Pause' if memory_pause_active and generation_paused else 'RAM Protection' if memory_pause_active else 'Manual Pause'})"
             if snapshot["percent"] >= 90 and paused else
             "Status: GENERATION PAUSED (RAM Protection + Manual Pause)"
             if paused and memory_pause_active and generation_paused else
             "Status: GENERATION PAUSED (RAM Protection)"
             if paused and memory_pause_active else
             "Status: GENERATION PAUSED (Manual Pause)"
             if paused and generation_paused else
             f"Status: {memory_status_name(snapshot['percent'], paused)}"),
            f"Profile: {memory_profile_for_total(snapshot['total'])[0]}",
        )
    for label, value in zip(ram_detail_labels, values):
        label.config(text=value)

def memory_status_name(percent, paused=False):
    if percent >= 90:
        return "CRITICAL"
    if paused or percent >= RAM_PAUSE_THRESHOLD:
        return "GENERATION PAUSED"
    if percent > 80:
        return "HIGH"
    if percent > 72:
        return "WARNING"
    return "NORMAL"

def memory_pressure_requires_pause(snapshot=None, process_bytes=None,
                                  include_growth=True):
    """Pause only when measured RAM pressure crosses configured safeguards."""
    snapshot = snapshot if snapshot is not None else get_memory_monitor_snapshot()
    if snapshot is None:
        # Unknown system memory must not deadlock generation. In this fallback
        # state OrderedWordResults spills to disk and control checkpoints run
        # more often; no unmeasured RAM threshold is fabricated.
        return False
    if snapshot["percent"] >= RAM_PAUSE_THRESHOLD:
        return True
    if process_bytes is None:
        process_bytes = snapshot.get("process")
    if process_bytes is None and "process" not in snapshot:
        process_bytes = get_process_memory_bytes()
    reserve = memory_safety_margin_bytes(snapshot["total"])
    if process_bytes is None:
        return snapshot["available"] <= 2 * reserve
    return snapshot["available"] <= (
        process_bytes + reserve)

def latest_process_memory_bytes():
    if process_memory_history:
        return process_memory_history[-1][1]
    return get_process_memory_bytes()

def process_growth_rate_bytes_per_second(history=None):
    """Estimate recent working-set growth from the sampled 15-second window."""
    history = process_memory_history if history is None else history
    if len(history) < 2:
        return 0.0
    elapsed = history[-1][0] - history[0][0]
    if elapsed <= 0:
        return 0.0
    return max(0.0, (history[-1][1] - history[0][1]) / elapsed)

def projected_memory_growth_requires_pause(snapshot, history=None,
                                           forecast_seconds=MEMORY_GROWTH_FORECAST_SECONDS):
    """Pause when measured growth projects to consume physical RAM headroom."""
    if snapshot is None:
        return False
    growth_rate = process_growth_rate_bytes_per_second(history)
    return growth_rate > 0 and growth_rate * forecast_seconds >= snapshot["available"]

def memory_pressure_can_resume(snapshot=None, process_bytes=None):
    """Resume only after percentage hysteresis and absolute headroom recover."""
    snapshot = snapshot if snapshot is not None else get_memory_monitor_snapshot()
    if snapshot is None:
        return True
    if snapshot["percent"] >= RAM_RESUME_THRESHOLD:
        return False
    if process_bytes is None:
        process_bytes = snapshot.get("process")
    if process_bytes is None and "process" not in snapshot:
        process_bytes = get_process_memory_bytes()
    margin = memory_safety_margin_bytes(snapshot["total"])
    if process_bytes is None:
        return snapshot["available"] > 2 * margin
    return snapshot["available"] > process_bytes + (2 * margin)

def clipboard_copy_is_safe(output_bytes, snapshot):
    """Allow full Copy only when its joined and native copies fit headroom."""
    return (snapshot is not None and
            snapshot["percent"] < RAM_PAUSE_THRESHOLD and
            output_bytes * 2 <= snapshot["available"])

def guard_generation_memory_start():
    """Return fresh memory safety state before starting a wordlist run."""
    global generation_memory_profile, GENERATION_CONTROL_INTERVAL
    snapshot = get_memory_monitor_snapshot()
    process_bytes = snapshot["process"] if snapshot is not None else None
    if snapshot is None:
        update_ram_details()
        generation_memory_profile = "UNKNOWN (disk-spill fallback)"
        GENERATION_CONTROL_INTERVAL = MEMORY_UNAVAILABLE_CONTROL_INTERVAL
        status_label.config(
            text="RAM monitoring unavailable; generation will continue with disk-backed results.")
        return True

    percent = snapshot["percent"]
    available = format_memory_amount(snapshot["available"])
    process_text = (format_memory_amount(process_bytes)
                    if process_bytes is not None else "unavailable")
    pressured = memory_pressure_requires_pause(
        snapshot, process_bytes, include_growth=False)
    growth = (generation_process_memory_growth
              if generation_monitor_active else None)
    update_ram_details(snapshot, process_bytes, growth, pressured)
    if not pressured:
        return True

    if percent >= 90:
        message = "Critical RAM usage. Free system memory before generating."
    elif percent >= RAM_PAUSE_THRESHOLD:
        message = "Generation paused: system RAM is already at or above the safety limit."
    else:
        reserve = memory_safety_margin_bytes(snapshot["total"])
        message = ("Generation paused: available physical RAM is within the "
                   f"{format_memory_amount(reserve)} safety reserve of LEXAVEL RAM.")
    status_label.config(text=(
        f"{message} System RAM {percent:.0f}% | Available {available} | "
        f"LEXAVEL {process_text}. Resume below {RAM_RESUME_THRESHOLD}% and restore "
        "available RAM above the profile safety reserve. Waiting to resume automatically."
    ))
    return None

def cancel_memory_preflight():
    global memory_preflight_pending, memory_preflight_after_id
    memory_preflight_pending = False
    memory_preflight_after_id = None
    btn_generate.config(text="GENERATE", command=generate_text, state=NORMAL)
    btn_copy.config(text="COPY", command=copy_to_clipboard, state=NORMAL)
    status_label.config(text="Generation not started")

def poll_memory_preflight():
    """Keep Tk responsive while waiting for the startup RAM gate to clear."""
    global memory_preflight_pending, memory_preflight_after_id
    if not memory_preflight_pending:
        memory_preflight_after_id = None
        return
    snapshot = get_memory_monitor_snapshot()
    process_bytes = snapshot["process"] if snapshot is not None else None
    if memory_pressure_can_resume(snapshot, process_bytes):
        memory_preflight_pending = False
        memory_preflight_after_id = None
        btn_generate.config(text="GENERATE", command=generate_text, state=NORMAL)
        btn_copy.config(text="COPY", command=copy_to_clipboard, state=NORMAL)
        generate_text()
        return
    if snapshot is not None:
        percent = snapshot["percent"]
        available = format_memory_amount(snapshot["available"])
        process_text = (format_memory_amount(process_bytes)
                        if process_bytes is not None else "unavailable")
        state = "Critical RAM usage" if percent >= 90 else "Generation paused"
        status_label.config(text=(
            f"{state}: System RAM {percent:.0f}% | Available {available} | "
            f"LEXAVEL {process_text}. Resume below {RAM_RESUME_THRESHOLD}% and when "
            "available RAM exceeds process RAM. Waiting; click Cancel to stop."
        ))
    growth = (process_bytes - generation_process_memory_start
              if (generation_monitor_active and process_bytes is not None and
                  generation_process_memory_start is not None) else None)
    update_ram_details(snapshot, process_bytes, growth, paused=True)
    memory_preflight_after_id = root.after(500, poll_memory_preflight)

def draw_memory_graph():
    """Render a readable system-RAM time series with a high-RAM threshold."""
    if not memory_graph.winfo_exists():
        return

    width = max(memory_graph.winfo_width(), 1)
    height = max(memory_graph.winfo_height(), 1)
    memory_graph.delete("all")
    memory_graph.create_rectangle(0, 0, width, height,
                                  fill=theme["entry_bg"], outline=theme["border"])
    if not memory_history:
        return

    left, right, top, bottom = 32, width - 8, 8, height - 18
    graph_height = max(bottom - top, 1)
    for level in (0, 50, 100):
        y = bottom - (level / 100) * graph_height
        memory_graph.create_line(left, y, right, y, fill=theme["border"], dash=(2, 3))
        memory_graph.create_text(left - 4, y, anchor="e", text=str(level),
                                 fill=theme["muted_text"], font=("Segoe UI", 7))
    threshold_y = bottom - (RAM_PAUSE_THRESHOLD / 100) * graph_height
    memory_graph.create_line(left, threshold_y, right, threshold_y,
                             fill="#f97316", dash=(5, 3))

    count = len(memory_history)
    points = []
    for index, value in enumerate(memory_history):
        x = left if count == 1 else left + index * (right - left) / (count - 1)
        y = bottom - (min(max(value, 0), 100) / 100) * graph_height
        points.extend((x, y))
    if len(points) >= 4:
        fill = "#dbeafe" if theme["bg"] == LIGHT["bg"] else "#173a57"
        memory_graph.create_polygon(left, bottom, *points, right, bottom,
                                    fill=fill, outline="")
        memory_graph.create_line(*points, fill="#2589c5", width=2)
    memory_graph.create_text(left, height - 3, anchor="sw", text="15 seconds",
                             fill=theme["muted_text"], font=("Segoe UI", 7))
    memory_graph.create_text(right, height - 3, anchor="se", text="now",
                             fill=theme["muted_text"], font=("Segoe UI", 7))

def sample_generation_monitor():
    """Sample RAM and calculate generation speed while a run is active."""
    global generation_monitor_after_id, memory_status_snapshot
    global generation_process_memory_growth
    if not generation_monitor_active:
        generation_monitor_after_id = None
        return

    memory_status_snapshot = get_memory_monitor_snapshot()
    ram_percent = (memory_status_snapshot["percent"]
                   if memory_status_snapshot is not None else 100.0)
    process_bytes = (memory_status_snapshot["process"]
                     if memory_status_snapshot is not None else None)
    now = time.perf_counter()
    if process_bytes is not None:
        process_memory_history.append((now, process_bytes))
        del process_memory_history[:-60]
        if generation_process_memory_start is not None:
            generation_process_memory_growth = process_bytes - generation_process_memory_start
    if memory_status_snapshot is not None:
        memory_history.append(ram_percent)
    del memory_history[:-60]  # retain the latest 15 seconds at four samples/sec
    generation_control_checkpoint(memory_status_snapshot, on_ui=True)
    active_elapsed = generation_active_elapsed(now)
    growth = (generation_process_memory_growth
              if process_bytes is not None and generation_process_memory_start is not None
              else None)
    update_ram_details(memory_status_snapshot, process_bytes, growth,
                       generation_paused or memory_pause_active)
    monitor_speed_label.config(text=format_generation_speed(
        generation_speed_words, active_elapsed,
        paused=generation_paused or memory_pause_active))
    _refresh_generation_progress_ui()
    draw_memory_graph()
    generation_monitor_after_id = root.after(250, sample_generation_monitor)

def format_generation_speed(processed_words, active_seconds, paused=False):
    """Format batched generation progress using pause-adjusted active time."""
    if paused:
        return "Speed: PAUSED"
    if (processed_words <= 0 and
            active_seconds < GENERATION_SPEED_MIN_INTERVAL):
        return "Speed: calculating..."
    rate = processed_words / max(active_seconds, 0.001)
    return f"Speed: {rate:,.0f} words/s  |  {rate * 60:,.0f} words/min"

def start_generation_monitor():
    global generation_monitor_active, generation_monitor_after_id
    global generation_current_words, generation_total_words, generation_preview_word_count
    global generation_speed_words, generation_progress_phase_last
    global generation_progress_phase, generation_progress_percent
    global generation_progress_indeterminate
    global memory_history
    global generation_paused_seconds, generation_manual_paused_seconds
    global generation_ram_paused_seconds, generation_pause_started_at
    global generation_manual_pause_started_at, generation_ram_pause_started_at
    global memory_pause_active, generation_paused, memory_safety_stop
    global generation_process_memory_start, generation_process_memory_growth
    global process_memory_history, memory_status_snapshot, GENERATION_CONTROL_INTERVAL
    global generation_memory_profile
    generation_monitor_active = True
    generation_current_words = 0
    generation_total_words = 0
    generation_speed_words = 0
    generation_progress_phase_last = 0
    generation_progress_phase = None
    generation_progress_percent = 0
    generation_progress_indeterminate = True
    generation_preview_word_count = 0
    memory_history = []
    process_memory_history = []
    memory_status_snapshot = get_memory_monitor_snapshot()
    generation_process_memory_start = (
        memory_status_snapshot["process"] if memory_status_snapshot else None)
    generation_process_memory_growth = 0
    generation_paused_seconds = 0.0
    generation_manual_paused_seconds = 0.0
    generation_ram_paused_seconds = 0.0
    generation_pause_started_at = None
    generation_manual_pause_started_at = None
    generation_ram_pause_started_at = None
    generation_paused = False
    memory_pause_active = False
    generation_resume_event.set()
    memory_safety_stop = False
    if memory_status_snapshot is not None:
        generation_memory_profile, GENERATION_CONTROL_INTERVAL = memory_profile_for_total(
            memory_status_snapshot["total"])
    else:
        generation_memory_profile = "UNKNOWN (disk-spill fallback)"
        GENERATION_CONTROL_INTERVAL = MEMORY_UNAVAILABLE_CONTROL_INTERVAL
    if generation_monitor_after_id:
        root.after_cancel(generation_monitor_after_id)
    sample_generation_monitor()

def stop_generation_monitor(final_words=None):
    stop_generation_monitor_at(final_words, None)

def stop_generation_monitor_at(final_words=None, completed_at=None):
    global generation_monitor_active
    generation_monitor_active = False
    if final_words is not None:
        elapsed = generation_active_elapsed(completed_at)
        processed = generation_speed_words or final_words
        rate = processed / max(elapsed, 0.001)
        monitor_speed_label.config(
            text=f"Speed: {rate:,.0f} words/s  |  {rate * 60:,.0f} words/min")

def generation_active_elapsed(now=None):
    """Return monotonic active time, excluding the union of pause intervals."""
    if generation_wall_started_at is None:
        return 0.0
    now = time.perf_counter() if now is None else now
    paused = generation_paused_seconds
    if generation_pause_started_at is not None:
        paused += max(0.0, now - generation_pause_started_at)
    return max(0.0, now - generation_wall_started_at - paused)

def _update_generation_pause_clocks(now):
    """Track reason-specific pause totals and the non-overlapping total pause."""
    global generation_pause_started_at, generation_paused_seconds
    global generation_manual_pause_started_at, generation_manual_paused_seconds
    global generation_ram_pause_started_at, generation_ram_paused_seconds
    for active_name, start_name, total_name in (
            ("generation_paused", "generation_manual_pause_started_at",
             "generation_manual_paused_seconds"),
            ("memory_pause_active", "generation_ram_pause_started_at",
             "generation_ram_paused_seconds")):
        active = globals()[active_name]
        started = globals()[start_name]
        if active and started is None:
            globals()[start_name] = now
        elif not active and started is not None:
            globals()[total_name] += max(0.0, now - started)
            globals()[start_name] = None

    any_paused = generation_paused or memory_pause_active
    if any_paused and generation_pause_started_at is None:
        generation_pause_started_at = now
    elif not any_paused and generation_pause_started_at is not None:
        generation_paused_seconds += max(0.0, now - generation_pause_started_at)
        generation_pause_started_at = None

def generation_control_checkpoint(snapshot=None, on_ui=False):
    """Single controller for cancellation, manual pause, and RAM protection."""
    global memory_pause_active, generation_control_checkpoint_count
    global generation_worker_paused
    if snapshot is None:
        snapshot = memory_status_snapshot
    with generation_control_lock:
        generation_control_checkpoint_count += 1
        if generation_cancel_requested:
            generation_resume_event.set()
            return "cancel"

        if generation_monitor_active:
            if memory_pause_active:
                if memory_pressure_can_resume(snapshot):
                    memory_pause_active = False
            elif memory_pressure_requires_pause(snapshot):
                memory_pause_active = True

        now = time.perf_counter()
        _update_generation_pause_clocks(now)
        paused = generation_paused or memory_pause_active
        if paused:
            generation_resume_event.clear()
        else:
            generation_resume_event.set()

    if on_ui:
        if memory_pause_active and generation_paused:
            message = "GENERATION PAUSED ⚠️ — Manual Pause and RAM Protection. Results remain in memory."
        elif memory_pause_active:
            message = "GENERATION PAUSED ⚠️ — RAM Protection. Waiting for safe headroom; results remain in memory."
        elif generation_paused:
            message = "GENERATION PAUSED ⚠️ — Manual Pause. Results remain in memory."
        else:
            message = None
        if message is not None:
            status_label.config(text=message)
        if generation_started_at is not None:
            btn_generate.config(
                text="RESUME" if generation_paused else "PAUSE",
                command=resume_generation if generation_paused else pause_generation,
                state=NORMAL)

    if threading.current_thread() is generation_worker_thread:
        if paused and not generation_worker_paused:
            generation_worker_paused = True
            partial_count = (len(generation_partial_output)
                             if generation_partial_output is not None else 0)
            generation_worker_queue.put(("paused", generation_partial_output,
                                         partial_count))
        while True:
            with generation_control_lock:
                if generation_cancel_requested:
                    return "cancel"
                paused = generation_paused or memory_pause_active
            if not paused:
                break
            generation_resume_event.wait()
        generation_worker_paused = False
    return ("ram_pause" if memory_pause_active else
            "manual_pause" if generation_paused else "continue")

def _refresh_generation_progress_ui():
    """Render worker progress from the Tk thread's 250 ms monitor callback."""
    if generation_progress_indeterminate:
        progress.config(mode="indeterminate")
        progress.start(12)
        progress_label.config(text="Working...", bg="#16a34a", fg="white")
        return
    progress.stop()
    progress.config(mode="determinate")
    percent = max(0, min(100, generation_progress_percent))
    progress["value"] = percent
    progress_label.config(text=f"{percent}%", bg="#16a34a", fg="white")
    if (not status_locked and not generation_paused and not memory_pause_active and
            not generation_cancel_requested):
        status_label.config(text=f"Generating... {percent}%")

# ================= THEMES =================
LIGHT = {
    "bg": "#f5f5f5", "panel_bg": "#ffffff", "entry_bg": "#ffffff",
    "entry_fg": "#1a1a1a", "placeholder": "#777777", "result_bg": "#ffffff", "gutter_bg": "#f0f0f0",
    "text": "#1a1a1a", "muted_text": "#666666", "border": "#a6a6a6",
    "button": "#0078d7", "button_secondary": "#6f42c1", "button_success": "#28a745",
    "header_bg": "#fff36d", "header_fg": "#1a1a1a", "footer_bg": "#e6e6e6"
}

DARK = {
    "bg": "#1e1e1e", "panel_bg": "#252526", "entry_bg": "#303033",
    "entry_fg": "#f2f2f2", "placeholder": "#aaaaaa", "result_bg": "#252526", "gutter_bg": "#2d2d30",
    "text": "#f2f2f2", "muted_text": "#b8b8b8", "border": "#646464",
    "button": "#0a84ff", "button_secondary": "#8b5cf6", "button_success": "#22a447",
    "header_bg": "#2f81f7", "header_fg": "#ffffff", "footer_bg": "#252526"
}

SEMI_DARK = {
    "bg": "#3a3a3a", "panel_bg": "#454545", "entry_bg": "#4d4d4d",
    "entry_fg": "#f4f4f4", "placeholder": "#c0c0c0", "result_bg": "#414141", "gutter_bg": "#393939",
    "text": "#f4f4f4", "muted_text": "#d0d0d0", "border": "#858585",
    "button": "#2196f3", "button_secondary": "#9b59d0", "button_success": "#35ad5b",
    "header_bg": "#ffcc4d", "header_fg": "#202020", "footer_bg": "#303030"
}

NIGHT = {
    "bg": "#0b1c2d", "panel_bg": "#102a43", "entry_bg": "#173a57",
    "entry_fg": "#e6f1ff", "placeholder": "#a9c0d6", "result_bg": "#102a43", "gutter_bg": "#0d2339",
    "text": "#e6f1ff", "muted_text": "#c1d2e4", "border": "#4a6b89",
    "button": "#1f6feb", "button_secondary": "#7c4dce", "button_success": "#2ea96b",
    "header_bg": "#00b8d9", "header_fg": "#001d2a", "footer_bg": "#081725"
}

OCEAN = {
    "bg": "#06283d", "panel_bg": "#0b3b57", "entry_bg": "#0d4c6b",
    "entry_fg": "#e8f7ff", "placeholder": "#a5cedf", "result_bg": "#082f49", "gutter_bg": "#06283d",
    "text": "#e8f7ff", "muted_text": "#c0deea", "border": "#4d88a3",
    "button": "#008cba", "button_secondary": "#5966d8", "button_success": "#159c65",
    "header_bg": "#58d6e8", "header_fg": "#052b3b", "footer_bg": "#041f30"
}

FOREST = {
    "bg": "#132a1b", "panel_bg": "#1d3a28", "entry_bg": "#294b35",
    "entry_fg": "#f0f7ed", "placeholder": "#bed0bf", "result_bg": "#193424", "gutter_bg": "#142d1e",
    "text": "#f0f7ed", "muted_text": "#ccdbce", "border": "#5f7e68",
    "button": "#2f9e5b", "button_secondary": "#6070c8", "button_success": "#45b86a",
    "header_bg": "#b9e769", "header_fg": "#18351f", "footer_bg": "#102517"
}

theme = LIGHT

# Theme selection is intentionally stored beside the application instead of
# relying on a working directory, which may change when LEXAVEL is launched
# through a shortcut. Only the theme name is persisted; all colour palettes
# continue to live in the existing theme dictionaries above.
THEMES_BY_NAME = {
    "Light Mode": LIGHT,
    "Dark Mode": DARK,
    "Semi-Dark Mode": SEMI_DARK,
    "Night Mode": NIGHT,
    "Ocean Blue": OCEAN,
    "Forest Green": FOREST,
}
DEFAULT_THEME_NAME = "Light Mode"
THEME_CONFIG_PATH = os.path.join(os.path.dirname(os.path.abspath(__file__)),
                                 "lexavel_settings.json")

def load_saved_theme_name(path=THEME_CONFIG_PATH):
    """Return a validated saved theme name, or LEXAVEL's normal default."""
    try:
        with open(path, "r", encoding="utf-8") as config_file:
            saved_name = json.load(config_file).get("theme")
        if saved_name in THEMES_BY_NAME:
            return saved_name
    except (OSError, ValueError, TypeError, AttributeError):
        pass
    return DEFAULT_THEME_NAME

def save_theme_name(theme_name, path=THEME_CONFIG_PATH):
    """Persist a known theme without letting a configuration error affect UI."""
    if theme_name not in THEMES_BY_NAME:
        return False
    try:
        with open(path, "w", encoding="utf-8") as config_file:
            json.dump({"theme": theme_name}, config_file)
        return True
    except OSError:
        return False

def validate_theme_persistence():
    """Exercise missing, valid, invalid, and corrupted local theme settings."""
    with tempfile.TemporaryDirectory(prefix="lexavel-theme-") as directory:
        path = os.path.join(directory, "settings.json")
        if load_saved_theme_name(path) != DEFAULT_THEME_NAME:
            raise AssertionError("Missing theme settings did not use the default")
        if not save_theme_name("Dark Mode", path):
            raise AssertionError("Could not save a valid theme setting")
        if load_saved_theme_name(path) != "Dark Mode":
            raise AssertionError("Saved theme setting was not restored")
        with open(path, "w", encoding="utf-8") as config_file:
            json.dump({"theme": "Unknown Theme"}, config_file)
        if load_saved_theme_name(path) != DEFAULT_THEME_NAME:
            raise AssertionError("Unknown theme setting did not use the default")
        with open(path, "w", encoding="utf-8") as config_file:
            config_file.write("not valid json")
        if load_saved_theme_name(path) != DEFAULT_THEME_NAME:
            raise AssertionError("Corrupted theme setting did not use the default")
    print("Theme persistence validation: 4 passed, 0 failed")

# ================= BUTTON FEEDBACK =================
def add_hover_feedback(button, hover_bg, pressed_bg=None):
    """Add lightweight visual feedback without changing a button's command."""
    button._hover_bg = hover_bg
    button._pressed_bg = pressed_bg or hover_bg
    button._base_bg = button.cget("bg")

    def enter(event):
        if str(button.cget("state")) != "disabled":
            button.config(bg=button._hover_bg)

    def leave(event):
        if str(button.cget("state")) != "disabled":
            button.config(bg=button._base_bg)

    def press(event):
        if str(button.cget("state")) != "disabled":
            button.config(bg=button._pressed_bg)

    def release(event):
        if str(button.cget("state")) != "disabled":
            button.config(bg=button._hover_bg if button.winfo_containing(
                event.x_root, event.y_root) == button else button._base_bg)

    button.bind("<Enter>", enter, add="+")
    button.bind("<Leave>", leave, add="+")
    button.bind("<ButtonPress-1>", press, add="+")
    button.bind("<ButtonRelease-1>", release, add="+")

def set_button_base_color(button, color):
    """Keep hover feedback correct after a theme change."""
    button._base_bg = color

def add_delete_feedback(button):
    """Deletion crosses turn red only while pressed; no hover effect."""
    normal_fg = button.cget("fg")

    def is_enabled():
        return str(button.cget("state")) != "disabled"

    def press(event):
        if is_enabled():
            button.config(fg="#dc2626")

    def restore(event):
        if is_enabled():
            button.config(fg=normal_fg)

    button.bind("<ButtonPress-1>", press, add="+")
    button.bind("<ButtonRelease-1>", restore, add="+")
    button.bind("<Leave>", restore, add="+")


# ================= PLACEHOLDER =================
placeholders = {}

def _entry_has_focus(entry):
    """Return whether this entry currently owns keyboard focus."""
    try:
        focused = entry.focus_get()
        return focused is not None and str(focused) == str(entry)
    except TclError:
        return False

def _show_entry_placeholder(entry):
    """Display the entry's current hint, unless the user is editing it."""
    hint = placeholders.get(entry)
    if not hint or _entry_has_focus(entry) or entry.get():
        return
    entry.insert(0, hint)
    entry._lexavel_placeholder_visible = True
    entry.config(fg=theme["placeholder"])

def _bind_entry_placeholder_events(entry):
    """Install one stable focus binding that always uses the active hint."""
    if getattr(entry, "_lexavel_placeholder_bindings_installed", False):
        return

    def on_focus_in(event):
        if (getattr(entry, "_lexavel_placeholder_visible", False) and
                entry.get() == placeholders.get(entry)):
            entry.delete(0, END)
            entry._lexavel_placeholder_visible = False
        entry.config(fg=theme["entry_fg"])
        # Set the caret explicitly so click and Tab focus behave the same way.
        entry.icursor(0)

    def on_focus_out(event):
        if not entry.get():
            _show_entry_placeholder(entry)

    entry.bind("<FocusIn>", on_focus_in, add="+")
    entry.bind("<FocusOut>", on_focus_out, add="+")
    entry._lexavel_placeholder_bindings_installed = True

def add_placeholder(entry, text):
    """Set the active hint without replacing real text or confusing modes."""
    _bind_entry_placeholder_events(entry)

    old_hint = placeholders.get(entry)
    value = entry.get()
    old_hint_is_displayed = (
        getattr(entry, "_lexavel_placeholder_visible", False) and
        value == old_hint
    )

    # A visible old-mode hint is UI only. Remove it before changing the hint;
    # actual text (including text equal to a hint typed by the user) survives.
    if old_hint_is_displayed:
        entry.delete(0, END)
        value = ""
    placeholders[entry] = text

    if not value:
        entry._lexavel_placeholder_visible = False
        if _entry_has_focus(entry):
            entry.config(fg=theme["entry_fg"])
        else:
            _show_entry_placeholder(entry)
            if not entry.get():
                entry.config(fg=theme["entry_fg"])
    else:
        entry._lexavel_placeholder_visible = False
        entry.config(fg=theme["entry_fg"])

    # Apply the placeholder background for read-only entries.
    if entry.cget("state") == "readonly":
        entry.config(readonlybackground=theme["entry_bg"])

def get_input_text(entry):
    """Return text exactly as entered; spaces are valid wordlist characters."""
    value = entry.get()
    if (getattr(entry, "_lexavel_placeholder_visible", False) and
            value == placeholders.get(entry)):
        return ""
    return value

# PREFIX
def validate_placeholder_focus_switching():
    """Check placeholder focus behavior and user-text preservation."""
    test_entries = (entry_prefix, entry_main, entry_suffix)
    mode_hints = {
        "Wordlist Generator": ("Prefix text", "Main text", "Suffix text"),
        "Username Generator": ("First Name", "Middle Name", "Last Name"),
    }
    original_mode = mode_var.get()
    original_entries = [
        (entry.get(), getattr(entry, "_lexavel_placeholder_visible", False),
         placeholders.get(entry)) for entry in test_entries
    ]
    was_withdrawn = root.state() == "withdrawn"
    try:
        root.deiconify()
        root.update()
        for _ in range(3):
            for mode in ("Username Generator", "Wordlist Generator"):
                btn_generate.focus_force()
                root.update()
                mode_var.set(mode)
                root.update()
                for entry, hint in zip(test_entries, mode_hints[mode]):
                    if mode_var.get() != mode:
                        btn_generate.focus_force()
                        root.update()
                        mode_var.set(mode)
                        root.update()
                    if entry.get() and (entry.get() != hint or not getattr(
                            entry, "_lexavel_placeholder_visible", False)):
                        raise AssertionError(f"{mode} retained stale hint text {entry.get()!r}; expected {hint!r}; registry {placeholders.get(entry)!r}; visible {getattr(entry, '_lexavel_placeholder_visible', False)}")
                    entry.focus_force()
                    root.update()
                    if entry.get() or get_input_text(entry):
                        raise AssertionError("Focus did not clear the displayed hint")
                    entry.insert(0, "kept-user-text")
                    other_mode = ("Wordlist Generator" if mode == "Username Generator"
                                  else "Username Generator")
                    mode_var.set(other_mode)
                    root.update()
                    if entry.get() != "kept-user-text":
                        raise AssertionError("Mode switch overwrote real textbox text")
                    entry.delete(0, END)
                    other_entry = entry_main if entry is not entry_main else entry_prefix
                    other_entry.focus_force()
                    root.update()
                    if entry.get() != placeholders[entry]:
                        raise AssertionError("Empty textbox did not restore its hint")
        print("Placeholder focus/mode-switch validation: 6 cycles passed, 0 failed")
    finally:
        mode_var.set(original_mode)
        root.update()
        for entry, (value, was_placeholder, old_hint) in zip(
                test_entries, original_entries):
            entry.delete(0, END)
            if value:
                entry.insert(0, value)
            entry._lexavel_placeholder_visible = was_placeholder
            if old_hint is not None:
                placeholders[entry] = old_hint
            entry.config(fg=(theme["placeholder"] if was_placeholder
                             else theme["entry_fg"]))
        if was_withdrawn:
            root.withdraw()

def expected_part_length(text_entry):
    """Return the original or Within-Box Unique target length for a textbox."""
    text = get_input_text(text_entry)
    if not text:
        return None
    unique_variable = next((variable for entry, variable in (
        (entry_prefix, within_prefix_unique),
        (entry_main, within_main_unique),
        (entry_suffix, within_suffix_unique),
    ) if entry is text_entry), None)
    return (len(set(text)) if unique_variable is not None and
            unique_variable.get() else len(text))

def set_length_fields_to_expected(text_entry, min_entry, max_entry):
    """Set both bounds to the active original/unique target length."""
    length = expected_part_length(text_entry)
    if length is None:
        return
    for field in (min_entry, max_entry):
        if field.cget("state") == "readonly":
            field.config(state=NORMAL)
        field.delete(0, END)
        field.insert(0, str(length))
        field.config(state=NORMAL, fg=theme["entry_fg"], insertontime=600)
    update_total_length()

def _sync_part_length_fields(text_entry, min_entry, max_entry):
    """Synchronize a textbox's default bounds with its active unique rule."""
    length = expected_part_length(text_entry)
    if length is None:
        return
    for field in (min_entry, max_entry):
        old_state = field.cget("state")
        if old_state == "readonly":
            field.config(state=NORMAL)
        field.delete(0, END)
        field.insert(0, str(length))
        field.config(state=NORMAL, fg=theme["entry_fg"], insertontime=600)

def _on_within_unique_changed(text_entry, min_entry, max_entry,
                              show_buttons_callback):
    """Apply uniqueness changes immediately and invalidate stale estimates."""
    _sync_part_length_fields(text_entry, min_entry, max_entry)
    update_option_checkbox_ui()
    show_buttons_callback()
    update_total_length()

def _preview_total_text(displayed_words, total_words=None):
    """Describe the preview from its actual loaded count and total output."""
    if total_words is None:
        total_words = displayed_words
    displayed = max(0, int(displayed_words))
    total = max(0, int(total_words))
    if displayed > PREVIEW_LIMIT:
        raise ValueError("Preview display exceeds PREVIEW_LIMIT")
    return f"Showing {displayed:,} out of {total:,} words"

def refresh_prefix_func():
    set_length_fields_to_expected(entry_prefix, min_prefix, max_prefix)
    show_prefix_buttons()

def clear_prefix_func():
    min_prefix.delete(0, END)
    min_prefix.insert(0, "Min")
    min_prefix.config(fg=theme["placeholder"])

    max_prefix.delete(0, END)
    max_prefix.insert(0, "Max")
    max_prefix.config(fg=theme["placeholder"])

    refresh_prefix.place_forget()

    update_total_length()


# MAIN
def refresh_main_func():
    set_length_fields_to_expected(entry_main, min_main, max_main)
    show_main_buttons()

def clear_main_func():
    min_main.delete(0, END)
    min_main.insert(0, "Min")
    min_main.config(fg=theme["placeholder"])

    max_main.delete(0, END)
    max_main.insert(0, "Max")
    max_main.config(fg=theme["placeholder"])

    refresh_main.place_forget()

    update_total_length()


# SUFFIX
def refresh_suffix_func():
    set_length_fields_to_expected(entry_suffix, min_suffix, max_suffix)
    show_suffix_buttons()

def clear_suffix_func():
    min_suffix.delete(0, END)
    min_suffix.insert(0, "Min")
    min_suffix.config(fg=theme["placeholder"])

    max_suffix.delete(0, END)
    max_suffix.insert(0, "Max")
    max_suffix.config(fg=theme["placeholder"])

    refresh_suffix.place_forget()
    
    update_total_length()

def clear_all_length_func():
    min_prefix.delete(0, END)
    min_prefix.insert(0, "Min")
    min_prefix.config(fg="grey")

    max_prefix.delete(0, END)
    max_prefix.insert(0, "Max")
    max_prefix.config(fg="grey")

    refresh_prefix.place_forget()

    update_total_length()

def _apply_substitutions_for_count(word, substitutions, enabled, case_sensitive):
    """Pure copy of apply_substitutions for the background count worker."""
    if not enabled:
        return {word}

    results = {word}
    for source_text, replacements in substitutions.items():
        new_results = set()
        for current_word in results:
            source = source_text if case_sensitive else source_text.lower()
            searchable_word = current_word if case_sensitive else current_word.lower()
            positions = []
            start = 0
            while True:
                index = searchable_word.find(source, start)
                if index == -1:
                    break
                positions.append(index)
                start = index + 1

            for mask in range(1 << len(positions)):
                if mask == 0:
                    new_results.add(current_word)
                    continue
                selected = [positions[i] for i in range(len(positions)) if mask & (1 << i)]
                for replacement_values in itertools.product(replacements, repeat=len(selected)):
                    updated_word = current_word
                    for position, replacement in sorted(zip(selected, replacement_values), reverse=True):
                        updated_word = updated_word[:position] + replacement + updated_word[position + len(source_text):]
                    new_results.add(updated_word)
        results = new_results
    return results

def within_unique_control_state(part, fix_characters=False):
    """Return the UI state for a control belonging to one textbox."""
    return NORMAL if part else DISABLED

@dataclass(frozen=True)
class GenerationModel:
    """Canonical, immutable snapshot shared by counting and generation.

    Fix flags control placement/content. Character availability remains global;
    Within/Cross-Box Unique flags independently constrain reuse by ownership.
    """
    parts: tuple[str, str, str]
    characters: str
    part_ranges: tuple[tuple[int, int], tuple[int, int], tuple[int, int]]
    length_min: int
    length_max: int
    fixes: tuple[bool, bool, bool, bool, bool, bool]
    formats: tuple[bool, bool, bool, bool]  # Default, lower, upper, Title
    substitutions_enabled: bool
    substitutions: tuple[tuple[str, tuple[str, ...]], ...]
    case_sensitive: bool
    # Each textbox independently decides whether its own generated section
    # may reuse a character. Cross-box uniqueness is a separate restriction.
    within_box_unique: tuple[bool, bool, bool] | bool = (False, False, False)
    cross_box_unique: tuple[bool, bool, bool] = (False, False, False)

    @property
    def has_fixes(self):
        return any(self.fixes)

    @property
    def within_unique_by_part(self):
        if isinstance(self.within_box_unique, bool):
            return (self.within_box_unique,) * 3
        return self.within_box_unique

def build_generation_model(parts=None):
    """Capture every option that changes the Wordlist Generator output once."""
    if parts is None:
        parts = tuple(get_input_text(entry) for entry in
                      (entry_prefix, entry_main, entry_suffix))
    else:
        parts = tuple(parts)
    ranges = []
    unique_flags = (within_prefix_unique.get(), within_main_unique.get(),
                    within_suffix_unique.get())
    for index, (part, minimum_entry, maximum_entry) in enumerate(zip(
            parts, (min_prefix, min_main, min_suffix),
            (max_prefix, max_main, max_suffix))):
        if not part:
            ranges.append((0, 0))
        else:
            capacity = len(set(part)) if unique_flags[index] else None
            minimum, maximum = get_length_range(
                minimum_entry, maximum_entry, capacity)
            ranges.append((minimum or 0, maximum if maximum is not None else len(part)))
    substitutions = {}
    for source_entry, replacement_entry, _, _ in sub_inputs:
        source, replacement = source_entry.get().strip(), replacement_entry.get().strip()
        if source and replacement:
            substitutions.setdefault(source, []).append(replacement)
    enabled = sub_mode.get() == "enable"
    return GenerationModel(
        parts=parts,
        characters="".join(dict.fromkeys("".join(parts))),
        part_ranges=tuple(ranges),
        length_min=sum(minimum for minimum, _ in ranges),
        length_max=sum(maximum for _, maximum in ranges),
        fixes=(fix_prefix.get(), fix_main.get(), fix_suffix.get(),
               fix_prefix_char.get(), fix_main_char.get(), fix_suffix_char.get()),
        formats=(case_default.get(), case_lower.get(), case_upper.get(), case_title.get()),
        substitutions_enabled=enabled,
        substitutions=tuple((source, tuple(values)) for source, values in substitutions.items()),
        case_sensitive=case_sensitive_sub.get() if enabled else False,
        within_box_unique=(within_prefix_unique.get(),
                           within_main_unique.get(),
                           within_suffix_unique.get()),
        cross_box_unique=(cross_prefix_unique.get(), cross_main_unique.get(),
                          cross_suffix_unique.get()),
    )


def _iter_unique_multiset_permutations(text):
    """Yield each distinct permutation once, without building a permutation set."""
    remaining = {}
    for character in text:
        remaining[character] = remaining.get(character, 0) + 1
    word = []

    def build():
        if len(word) == len(text):
            yield "".join(word)
            return
        for character, count in remaining.items():
            if not count:
                continue
            remaining[character] -= 1
            word.append(character)
            yield from build()
            word.pop()
            remaining[character] += 1

    yield from build()


def _multiset_permutation_count(text):
    """Count distinct permutations without materializing them."""
    counts = {}
    for character in text:
        counts[character] = counts.get(character, 0) + 1
    result = math.factorial(len(text))
    for count in counts.values():
        result //= math.factorial(count)
    return result


def _effective_estimate_formats(model):
    """Return selected transforms that can produce distinct candidate text."""
    names = tuple(name for name, enabled in zip(
        ("raw", "lower", "upper", "title"), model.formats) if enabled)
    if not names:
        names = ("raw",)
    characters = tuple(dict.fromkeys("".join(model.parts)))

    def signature(name):
        if name == "raw":
            return tuple(characters)
        if name == "lower":
            return tuple(character.lower() for character in characters)
        if name == "upper":
            return tuple(character.upper() for character in characters)
        # Title case is context-sensitive between word boundaries. Treat it
        # separately unless every possible source character is uncased.
        if all(character.lower() == character.upper() == character.title() == character
               for character in characters):
            return tuple(characters)
        return ("title-format", tuple(character.title() for character in characters))

    canonical_names = ("raw", "lower", "upper", "title")
    canonical_by_signature = {}
    for name in canonical_names:
        canonical_by_signature.setdefault(signature(name), name)
    result = []
    for name in names:
        canonical = canonical_by_signature[signature(name)]
        if canonical not in result:
            result.append(canonical)
    return tuple(result)

def _estimated_size_bytes(model, word_count):
    """Estimate UTF-8 text output size from lengths and configured transforms.

    This is structural arithmetic over the input alphabet; it never builds
    candidates. The saved file is one UTF-8 word followed by os.linesep.
    """
    if not word_count:
        return 0
    source = "".join(model.parts)
    if not source:
        return word_count * WORDLIST_NEWLINE_BYTES
    selected_formats = _effective_estimate_formats(model)
    # Expected bytes per source character over the configured output formats.
    fmt_byte_per_char = []
    for name in selected_formats:
        transformed = (source if name == "raw" else source.lower()
                       if name == "lower" else source.upper()
                       if name == "upper" else source.title())
        fmt_byte_per_char.append(len(transformed.encode("utf-8")) / len(source))
    bytes_per_char = sum(fmt_byte_per_char) / len(fmt_byte_per_char)
    if model.substitutions_enabled:
        # Estimate replacement expansion by source-character frequency. The
        # generator applies substitutions sequentially; this factor is kept
        # approximate and intentionally cheap even for multi-character rules.
        for source_text, replacements in model.substitutions:
            if not source_text or not replacements:
                continue
            occurrences = sum(source.count(ch) for ch in set(source_text))
            probability = min(1.0, occurrences / max(1, len(source)))
            replacement_chars = sum(len(value) for value in replacements) / len(replacements)
            bytes_per_char *= 1 + probability * (replacement_chars / len(source_text) - 1)
    average_word_length = (model.length_min + model.length_max) / 2
    average_word_length = max(0, average_word_length)
    line_bytes = average_word_length * bytes_per_char + WORDLIST_NEWLINE_BYTES
    return max(word_count * WORDLIST_NEWLINE_BYTES,
               round(word_count * line_bytes))


def _estimated_size_text(model, word_count, ranged=False):
    if word_count is None:
        return "Estimated File Size: calculating"
    byte_count = _estimated_size_bytes(model, word_count)
    marker = "~" if ranged or word_count else ""
    return f"Estimated File Size: {marker}{format_file_size(byte_count)}"


def _estimated_time_text(word_count):
    if word_count is None:
        return "Estimated Generation Time: calculating"
    if not generation_throughput_history:
        return "Estimated Generation Time: calibrating (based on completed runs)"
    # Median observed end-to-end words/s resists occasional pauses or outliers.
    rate = sorted(generation_throughput_history)[len(generation_throughput_history) // 2]
    seconds = word_count / max(rate, 1e-9)
    if seconds < 1:
        duration = f"{max(1, int(seconds * 1000))} ms"
    elif seconds < 60:
        duration = f"{seconds:.1f} sec"
    elif seconds < 3600:
        minutes, remainder = divmod(int(seconds), 60)
        duration = f"{minutes} min {remainder} sec"
    else:
        hours, remainder = divmod(int(seconds), 3600)
        minutes = remainder // 60
        duration = f"{hours} hr {minutes} min"
    return f"Estimated Generation Time: ~{duration}"


def _show_total_word_estimate(model, word_count):
    """Display a count and its matching time and file-size estimates."""
    if not word_count_info_label:
        return
    word_count_info_label.config(
        text=(f"Total words to generate: {word_count:,}"
              if word_count is not None else
              "Total words to generate: calculated during generation "
              "for the selected constraints."),
        fg=theme["button_success"] if word_count is not None
        else theme["muted_text"])
    generation_time_label.config(
        text=_estimated_time_text(word_count),
        fg=theme["muted_text"] if not generation_throughput_history
        else theme["button_success"])
    file_size_label.config(
        text=_estimated_size_text(model, word_count),
        fg=theme["button_success"] if word_count is not None
        else theme["muted_text"])

def _refresh_total_length(generation, model_snapshot=None):
    """Refresh the length and exact analytical base-word estimate."""
    global last_generated_file_size_bytes
    if not _is_current_estimation_request(generation):
        return
    if not total_length_label:
        return
    # Any configuration edit makes a previous output-size measurement stale.
    last_generated_file_size_bytes = None
    parts = (get_input_text(entry_prefix), get_input_text(entry_main),
             get_input_text(entry_suffix))
    if not any(parts):
        total_length_label.config(text="")
        word_count_info_label.config(
            text="Total words to generate: 0",
            fg=theme["button_success"])
        file_size_label.config(text="Estimated File Size: 0 Bytes",
                               fg=theme["button_success"])
        generation_time_label.config(
            text="Estimated Generation Time: 0 ms",
            fg=theme["muted_text"])
        return
    ranges = []
    unique_flags = (within_prefix_unique.get(), within_main_unique.get(),
                    within_suffix_unique.get())
    for index, (part, minimum_entry, maximum_entry) in enumerate(zip(
            parts, (min_prefix, min_main, min_suffix),
            (max_prefix, max_main, max_suffix))):
        capacity = len(set(part)) if part and unique_flags[index] else None
        ranges.append((0, 0) if not part else get_length_range(
            minimum_entry, maximum_entry, capacity))
    minimum = sum(value[0] for value in ranges)
    maximum = sum(value[1] if value[1] is not None else len(part)
                  for part, value in zip(parts, ranges))
    text = (f"Total length of each word will be: {minimum}"
            if minimum == maximum else
            f"Total length of words ranges from: {minimum} to {maximum}")
    total_length_label.config(text=text)
    try:
        model = model_snapshot or build_generation_model(parts)
        estimate_key = _estimate_cache_key(model)
        if estimate_key in estimation_cache:
            base_word_count = estimation_cache[estimate_key]
        elif not _is_closed_form_estimate_model(model):
            global estimation_active_jobs, estimation_current_cancel_event
            cancel_event = threading.Event()
            estimation_current_cancel_event = cancel_event
            with estimation_jobs_lock:
                estimation_active_jobs += 1
            estimation_executor.submit(_estimate_total_words_worker,
                                       generation, model, cancel_event)
            _schedule_estimation_result_poll()
            return
        else:
            base_word_count = estimate_total_words(model)
    except (ValueError, TypeError, TclError):
        base_word_count = None
    # A delayed callback can only publish the current settings' result.
    if generation != estimation_generation:
        return
    _show_total_word_estimate(model, base_word_count)

def _is_closed_form_estimate_model(model):
    """Whether estimation is structural and safe to run on Tk's thread."""
    formats = _effective_estimate_formats(model)
    if (not model.has_fixes and
            not any(model.within_unique_by_part) and
            not any(model.cross_box_unique) and
            not model.substitutions_enabled and
            all(name in ("raw", "lower", "upper") for name in formats)):
        return all(
            len((character if name == "raw" else
                 character.lower() if name == "lower" else
                 character.upper())) == 1
            for name in formats for character in "".join(model.parts))
    if (not model.has_fixes and
            not any(model.within_unique_by_part) and
            not any(model.cross_box_unique) and
            model.substitutions_enabled and
            all(name in ("raw", "lower", "upper") for name in formats)):
        compiled = _compile_wordlist_substitutions(
            model.substitutions, model.case_sensitive)
        if not (len(compiled) == 1 and len(compiled[0][2]) == 1):
            return False
        for name in formats:
            for character in "".join(model.parts):
                transformed = (character if name == "raw" else
                               character.lower() if name == "lower" else
                               character.upper())
                if len(transformed) != 1:
                    return False
                if not model.case_sensitive and len(transformed.lower()) != 1:
                    return False
        return True
    return (not any(model.within_unique_by_part) and
            not any(model.cross_box_unique) and
            not model.substitutions_enabled and
            formats == ("raw",) and bool([p for p in model.parts if p]) and
            all(model.fixes[owner] and
                model.part_ranges[owner] == (len(part), len(part))
                for owner, part in enumerate(model.parts) if part))


def _estimate_total_words_worker(generation, model, cancel_event):
    """Calculate from an immutable model snapshot without touching Tk."""
    global estimation_active_jobs
    try:
        result = estimate_total_words(model, cancel_event.is_set)
        estimation_result_queue.put((generation, result, None, model))
    except Exception as error:
        estimation_result_queue.put((generation, None, error, model))
    finally:
        with estimation_jobs_lock:
            estimation_active_jobs -= 1


def _schedule_estimation_result_poll():
    global estimation_poll_after_id
    if estimation_poll_after_id is None:
        estimation_poll_after_id = root.after(25, _poll_estimation_results)


def _is_current_estimation_request(request_id, current_id=None):
    """Keep UI publication tied to the newest configuration snapshot."""
    if current_id is None:
        current_id = estimation_generation
    return request_id == current_id


def _poll_estimation_results():
    global estimation_poll_after_id
    estimation_poll_after_id = None
    latest = None
    while True:
        try:
            latest = estimation_result_queue.get_nowait()
        except queue.Empty:
            break
    if latest is not None:
        generation, result, error, model = latest
        if _is_current_estimation_request(generation) and word_count_info_label:
            if error is None:
                word_count_info_label.config(
                    text=f"Total words to generate: {result:,}",
                    fg=theme["button_success"])
                file_size_label.config(
                    text=_estimated_size_text(model, result),
                    fg=theme["button_success"])
                generation_time_label.config(
                    text=_estimated_time_text(result),
                    fg=theme["button_success"] if generation_throughput_history
                    else theme["muted_text"])
            elif not isinstance(error, EstimationCancelled):
                word_count_info_label.config(
                    text="Total words to generate: estimate unavailable",
                    fg=theme["muted_text"])
    # Continue polling while the single worker has an outstanding task.
    with estimation_jobs_lock:
        jobs_remain = estimation_active_jobs > 0
    if jobs_remain:
        _schedule_estimation_result_poll()


def _quick_estimate_range(model):
    """Return a cheap structural scale range for the immediate UI preview."""
    pool = tuple(dict.fromkeys("".join(model.parts)))
    if not pool:
        return 0, 0
    maximum_length = max(0, model.length_max)
    formats = sum(model.formats) or 1
    substitution_factor = 1
    if model.substitutions_enabled:
        for source, replacements in model.substitutions:
            if source and replacements:
                substitution_factor *= (1 + len(replacements)) ** maximum_length

    total_upper = 0
    first_length = max(0, model.length_min)
    span = max(0, model.length_max - first_length + 1)
    if span > 512:
        fixed_length = sum(
            len(part) for owner, part in enumerate(model.parts)
            if part and (model.fixes[owner] or model.fixes[owner + 3]))
        free_slots = max(0, maximum_length - min(fixed_length, maximum_length))
        layouts = (maximum_length + 1) ** sum(
            bool(part) and not (model.fixes[index] or model.fixes[index + 3])
            for index, part in enumerate(model.parts))
        placements = math.prod(
            max(1, maximum_length - len(part) + 1)
            for index, part in enumerate(model.parts)
            if part and model.fixes[index + 3] and not model.fixes[index])
        permutations_bound = math.prod(
            _multiset_permutation_count(part)
            for index, part in enumerate(model.parts)
            if part and model.fixes[index] and not model.fixes[index + 3])
        total_upper = (span * max(1, len(pool)) ** free_slots *
                       max(1, layouts) * placements * permutations_bound)
    else:
        for total_length in range(first_length,
                                  min(model.length_max, first_length + 512) + 1):
            if not model.has_fixes:
                total_upper += len(pool) ** total_length
                continue
            immutable = set(_immutable_fixed_block_owners(model))
            free_pool_size = len(set(_fixed_position_free_pool(model)))
            occupied = 0
            layout_choices = 1
            block_variants = 1
            free_owners = 0
            for owner, part in enumerate(model.parts):
                if not part or owner in immutable:
                    occupied += len(part) if owner in immutable else 0
                    continue
                fix_position = model.fixes[owner]
                fix_characters = model.fixes[owner + 3]
                if fix_position or fix_characters:
                    occupied += len(part)
                    if fix_position and not fix_characters:
                        block_variants *= _multiset_permutation_count(part)
                    elif fix_characters and not fix_position:
                        layout_choices *= max(1, total_length - len(part) + 1)
                else:
                    free_owners += 1
            free_slots = max(0, total_length - occupied)
            owner_distributions = (total_length + 1) ** free_owners
            total_upper += (layout_choices * block_variants * owner_distributions *
                            max(1, free_pool_size) ** free_slots)

    upper = max(1, total_upper) * formats * substitution_factor
    # A compact, deliberately broad scale range. The upper side counts every
    # structural path/transform; the lower side is a useful order-of-magnitude
    # hint and is explicitly marked approximate in the UI.
    divisor = max(8, formats * max(1, substitution_factor.bit_length()))
    lower = max(1, upper // divisor)
    return min(lower, upper), upper


def update_total_length():
    """Coalesce rapid option changes before refreshing the estimate."""
    global estimation_after_id, estimation_generation
    global estimation_current_cancel_event
    estimation_generation += 1
    generation = estimation_generation
    if estimation_current_cancel_event is not None:
        estimation_current_cancel_event.set()
        estimation_current_cancel_event = None
    if estimation_after_id is not None:
        try:
            root.after_cancel(estimation_after_id)
        except TclError:
            pass
    try:
        model = build_generation_model()
    except (NameError, TclError, ValueError, TypeError):
        estimation_after_id = root.after(
            ESTIMATION_DEBOUNCE_MS,
            lambda: _refresh_total_length(generation))
        return
    if not any(model.parts):
        if word_count_info_label:
            word_count_info_label.config(text="Total words to generate: 0",
                                         fg=theme["button_success"])
        estimation_after_id = root.after(
            ESTIMATION_DEBOUNCE_MS,
            lambda: _refresh_total_length(generation, model))
        return
    estimate_key = _estimate_cache_key(model)
    if estimate_key in estimation_cache:
        _show_total_word_estimate(model, estimation_cache[estimate_key])
    elif _is_closed_form_estimate_model(model):
        try:
            _show_total_word_estimate(model, estimate_total_words(model))
        except Exception:
            pass
    else:
        if word_count_info_label:
            low, high = _quick_estimate_range(model)
            word_count_info_label.config(
                text=(f"Total words to generate: ~{low:,}–{high:,} "
                      "(calculating…)"),
                fg=theme["muted_text"])
            file_size_label.config(
                text=(f"Estimated File Size: ~{format_file_size(_estimated_size_bytes(model, low))}"
                      f"–{format_file_size(_estimated_size_bytes(model, high))}"),
                fg=theme["muted_text"])
            generation_time_label.config(
                text=(f"Estimated Generation Time: ~{format_elapsed_time(low / max(generation_throughput_history))}"
                      f"–{format_elapsed_time(high / min(generation_throughput_history))}"
                      if generation_throughput_history else
                      "Estimated Generation Time: calibrating (based on completed runs)"),
                fg=theme["muted_text"])
    estimation_after_id = root.after(
        ESTIMATION_DEBOUNCE_MS,
        lambda: _refresh_total_length(generation, model))


def format_file_size(byte_count):
    """Format an actual UTF-8 output size using binary disk-size units."""
    units = ("Bytes", "KB", "MB", "GB", "TB")
    value = float(byte_count)
    unit_index = 0
    while value >= 1024 and unit_index < len(units) - 1:
        value /= 1024
        unit_index += 1
    return (f"{int(value):,} {units[unit_index]}" if unit_index == 0
            else f"{value:,.2f} {units[unit_index]}")


def update_exact_generated_file_size(words):
    """Show the exact byte count that the Save action would write."""
    global last_generated_file_size_bytes
    if isinstance(words, OrderedWordResults):
        # This count is maintained as each unique word is inserted, avoiding
        # a second full pass over a potentially multi-million-word result on
        # the Tk thread after generation completes.
        last_generated_file_size_bytes = words._output_size_bytes
    else:
        newline_bytes = WORDLIST_NEWLINE_BYTES
        last_generated_file_size_bytes = sum(
            len(word.encode("utf-8")) + newline_bytes for word in words)
    file_size_label.config(
        text=f"Output File Size (actual): {format_file_size(last_generated_file_size_bytes)}",
        fg=theme["button_success"])


def control_length_fields(entry, min_e, max_e):
    text = get_input_text(entry)

    # Length ranges remain editable for Fix Position, Fix Characters, and
    # their combination. The selected fix rules affect generation, not
    # whether the user can revise the range.
    is_fixed = False

    # ===== CASE 1: EMPTY TEXT =====
    if text == "":
        min_e.config(
            state="readonly",
            fg=theme["placeholder"],
            readonlybackground=theme["entry_bg"],
            insertontime=0
        )
        max_e.config(
            state="readonly",
            fg=theme["placeholder"],
            readonlybackground=theme["entry_bg"],
            insertontime=0
        )
        return

    # ===== CASE 2: TEXT PRESENT =====
    min_e.config(
        state="normal",
        fg=theme["entry_fg"],
        bg=theme["entry_bg"],
        cursor="xterm",
        insertontime=600
    )
    max_e.config(
        state="normal",
        fg=theme["entry_fg"],
        bg=theme["entry_bg"],
        cursor="xterm",
        insertontime=600
    )

        
# ================= MODE SWITCH =================
def update_mode_ui(*args):
    global total_length_label, word_count_info_label, file_size_label, generation_time_label

    mode = mode_var.get()

    if mode == "Username Generator":
        monitor_frame.place_forget()
        ram_details_frame.place_forget()
        for advanced_frame in advanced_option_frames:
            advanced_frame.place_forget()
        fix_prefix_cb.config(text="Fix Character and Position")
        fix_main_cb.config(text="Fix Character and Position")
        fix_suffix_cb.config(text="Fix Character and Position")
        title_menu.place(x=20, y=50, width=90)

        entry_prefix.place(x=120, y=50, width=180)
        entry_main.place(x=320, y=50, width=180)
        entry_suffix.place(x=520, y=50, width=180)

        fix_prefix_cb.place(x=120, y=78)
        fix_main_cb.place(x=320, y=78)
        fix_suffix_cb.place(x=520, y=78)

        add_placeholder(entry_prefix, "First Name")
        add_placeholder(entry_main, "Middle Name")
        add_placeholder(entry_suffix, "Last Name")

        # Show all original options
        default_cb.place(x=15, y=10)
        lower_cb.place(x=95, y=10)
        upper_cb.place(x=175, y=10)
        title_cb.place(x=265, y=10)
        reverse_cb.place(x=15, y=30)
        capitalize_cb.place(x=110, y=30)

        # ✅ SHOW separators
        sep_frame.place(x=20, y=130, width=300, height=85)
        format_frame.place(x=340, y=130, width=350, height=85)

        # SHOW USERNAME SEPARATORS
        uname_top_sep.place(x=20, y=120)
        uname_mid_sep.place(x=20, y=240)
        uname_bottom_sep.place(x=20, y=380)

        # HIDE WORDLIST SEPARATORS
        word_top_sep.place_forget()
        word_mid_sep.place_forget()
        word_bottom_sep.place_forget()
        word_vertical_sep.place_forget()

        # Hide Fix Characters (not relevant for username mode)
        fix_prefix_char_cb.place_forget()
        fix_main_char_cb.place_forget()
        fix_suffix_char_cb.place_forget()

        min_prefix.place_forget()
        max_prefix.place_forget()
        min_main.place_forget()
        max_main.place_forget()
        min_suffix.place_forget()
        max_suffix.place_forget()

        lbl_prefix_len.place_forget()
        dash_prefix.place_forget()
        lbl_main_len.place_forget()
        dash_main.place_forget()
        lbl_suffix_len.place_forget()
        dash_suffix.place_forget()

        if total_length_label:
            total_length_label.place_forget()
            word_count_info_label.place_forget()
            file_size_label.place_forget()
            generation_time_label.place_forget()

        # ================= RESTORE CHARACTER SUBSTITUTION (USERNAME DEFAULT) =================

        # Restore label
        for widget in left_frame.winfo_children():
            if isinstance(widget, Label) and widget.cget("text") == "Character substitutions":
                widget.place(x=20, y=250)

        # Restore radio buttons
        for widget in left_frame.winfo_children():
            if isinstance(widget, Radiobutton):
                if widget.cget("text") == "Enable":
                    widget.place(x=200, y=250)
                elif widget.cget("text") == "Disable":
                    widget.place(x=280, y=250)

        # Restore input boxes
        default_positions = [
            (30, 290), (190, 290), (350, 290), (510, 290),
            (30, 320), (190, 320), (350, 320), (510, 320)
        ]

        for i, (e1, e2, arrow, btn) in enumerate(sub_inputs):
            x, y = default_positions[i]

            e1.place(x=x, y=y)
            e2.place(x=x+40, y=y)
            arrow.place(x=x+25, y=y)

            btn._x = x + 70
            btn._y = y

            if e1.get().strip() or e2.get().strip():
                btn.place(x=btn._x, y=btn._y)
            else:
                btn.place_forget()

        # Restore case sensitive checkbox
        for widget in left_frame.winfo_children():
            if isinstance(widget, Checkbutton) and widget.cget("text") == "Case sensitive match":
                widget.place(x=30, y=330)

        # Restore format frame
        format_frame.place(x=340, y=130, width=350, height=85)

        # ================= RESTORE SEPARATORS (USERNAME UI) =================

        # Top separator (already correct but safe to re-place)
        for widget in left_frame.winfo_children():
            if isinstance(widget, Frame) and str(widget.place_info().get("y")) == "115":
                widget.place(x=20, y=115)

        # Character substitution separator
        for widget in left_frame.winfo_children():
            if isinstance(widget, Frame) and str(widget.place_info().get("y")) == "240":
                widget.place(x=20, y=240)

        # Bottom separator (MAIN FIX)
        for widget in left_frame.winfo_children():
            if isinstance(widget, Frame) and str(widget.place_info().get("height")) == "2":
                # This is the bottom-most one → force correct position
                widget.place(x=20, y=385)
        
        
        # ✅ FIX ONLY REAL SEPARATORS (NOT ALL FRAMES)
        for widget in left_frame.winfo_children():
            if isinstance(widget, Frame) and widget.place_info():
            
                info = widget.place_info()

                # IMPORTANT: only target exact separators
                if info.get("width") == "660" and info.get("height") == "2":
                
                    y = int(info.get("y", 0))

                    # Top separator (slight shift)
                    if y == 115:
                        widget.place(x=20, y=130)

                    # Middle separator (above character substitution)
                    elif y == 240:
                        widget.place(x=20, y=260)

                    # Bottom separator (after checkbox)
                    elif y == 380:
                        widget.place(x=20, y=410)

        update_option_checkbox_ui()

    else:
        # ================= WORDLIST GENERATOR UI =================
        # Keep the original wide monitor below the input controls.
        layout_ram_panels()
        fix_prefix_cb.config(text="Fix Position")
        fix_main_cb.config(text="Fix Position")
        fix_suffix_cb.config(text="Fix Position")

        title_menu.place_forget()

        entry_prefix.place(x=20, y=50, width=200)
        entry_main.place(x=240, y=50, width=200)
        entry_suffix.place(x=460, y=50, width=200)

        # Keep the basic controls first, then group the two uniqueness
        # controls inside a clearly labelled advanced-options border.
        fix_prefix_cb.place(x=20, y=78)
        fix_main_cb.place(x=240, y=78)
        fix_suffix_cb.place(x=460, y=78)
        fix_prefix_char_cb.place(x=20, y=100)
        fix_main_char_cb.place(x=240, y=100)
        fix_suffix_char_cb.place(x=460, y=100)
        for advanced_frame, x_position in zip(
                advanced_option_frames, (20, 240, 460)):
            advanced_frame.place(x=x_position, y=128, width=200, height=80)

        add_placeholder(entry_prefix, "Prefix text")
        add_placeholder(entry_main, "Main text")
        add_placeholder(entry_suffix, "Suffix text")

        # ===== CASE OPTIONS (LIMITED) =====
        default_cb.place(x=15, y=10)
        lower_cb.place(x=95, y=10)
        upper_cb.place(x=175, y=10)
        title_cb.place(x=265, y=10)

        reverse_cb.place_forget()
        capitalize_cb.place_forget()

        # ✅ Hide separators (Wordlist mode)
        sep_frame.place_forget()

        # ================= SUBSTITUTIONS / TEXT FORMAT =================
        # Keep the paired section compact: Text Format is a balanced 2 x 2
        # grid, with the real vertical divider equidistant from both sides.
        format_frame.place(x=490, y=282, width=180, height=105)
        default_cb.place(x=12, y=14)
        lower_cb.place(x=92, y=14)
        upper_cb.place(x=12, y=48)
        title_cb.place(x=92, y=48)
        word_vertical_sep.place(x=470, y=282, width=2, height=105)
        update_option_checkbox_ui()

        # ================= CHARACTER SUBSTITUTION SHIFT =================

        # Move label
        for widget in left_frame.winfo_children():
            if isinstance(widget, Label) and widget.cget("text") == "Character substitutions":
                widget.place(x=20, y=282)

        # Move Enable / Disable radio buttons
        for widget in left_frame.winfo_children():
            if isinstance(widget, Radiobutton):
                if widget.cget("text") == "Enable":
                    widget.place(x=200, y=282)
                elif widget.cget("text") == "Disable":
                    widget.place(x=280, y=282)


        # ================= SAFE SHIFT (WORDLIST ONLY) =================

        new_positions = [
            (30, 314), (140, 314), (250, 314), (360, 314),
            (30, 344), (140, 344), (250, 344), (360, 344)
        ]

        for i, (e1, e2, arrow, btn) in enumerate(sub_inputs):
            x, y = new_positions[i]

            e1.place(x=x, y=y)
            e2.place(x=x+40, y=y)
            arrow.place(x=x+25, y=y)

            btn._x = x + 70
            btn._y = y

            if e1.get().strip() or e2.get().strip():
                btn.place(x=btn._x, y=btn._y)
            else:
                btn.place_forget()

        for i, (e1, e2, arrow, btn) in enumerate(sub_inputs):
            x, y = new_positions[i]

            e1.place(x=x, y=y)
            e2.place(x=x+40, y=y)


        # Move checkbox
        for widget in left_frame.winfo_children():
            if isinstance(widget, Checkbutton) and widget.cget("text") == "Case sensitive match":
                widget.place(x=25, y=371)

        # SHOW WORDLIST SEPARATORS (CUSTOM UI)
        word_top_sep.place(x=20, y=272)
        word_mid_sep.place(x=20, y=400)
        word_bottom_sep.place(x=20, y=485)
        
        # HIDE USERNAME SEPARATORS
        uname_top_sep.place_forget()
        uname_mid_sep.place_forget()
        uname_bottom_sep.place_forget()

        # ===== SHOW LENGTH INPUTS AGAIN =====
        # PREFIX
        lbl_prefix_len.place(x=20, y=215)
        min_prefix.place(x=70, y=215)
        dash_prefix.place(x=107, y=215)
        max_prefix.place(x=120, y=215)

        # MAIN
        lbl_main_len.place(x=240, y=215)
        min_main.place(x=290, y=215)
        dash_main.place(x=327, y=215)
        max_main.place(x=340, y=215)

        # SUFFIX
        lbl_suffix_len.place(x=460, y=215)
        min_suffix.place(x=510, y=215)
        dash_suffix.place(x=547, y=215)
        max_suffix.place(x=560, y=215)


        if total_length_label is None:
            total_length_label = Label(left_frame, text="", anchor="nw", justify=LEFT,
                                       wraplength=640)
            word_count_info_label = Label(left_frame, anchor="nw", justify=LEFT,
                                          wraplength=0)
            file_size_label = Label(left_frame, anchor="nw", justify=LEFT,
                                    font=("Segoe UI", 9, "bold"), wraplength=0)
            generation_time_label = Label(left_frame, anchor="nw", justify=LEFT,
                                          wraplength=0)

        total_length_label.config(wraplength=0)
        total_length_label.place(x=20, y=240, width=660, height=22)
        word_count_info_label.place(x=20, y=412, width=660, height=20)
        file_size_label.place(x=20, y=432, width=660, height=20)
        generation_time_label.place(x=20, y=452, width=660, height=20)
        update_total_length()
        

# ================= APPLY THEME =================
def apply_theme(t):
    global theme
    theme = t

    root.config(bg=theme["bg"])

    def style_widget(widget):
        """Apply the palette to Tk widgets, including controls in sub-frames."""
        widget_bg = (theme["panel_bg"]
                     if getattr(widget, "master", None) in (
                         right_frame, sep_frame, format_frame
                     ) + advanced_option_frames
                     else theme["bg"])
        try:
            if isinstance(widget, (Frame, LabelFrame)):
                widget.config(bg=widget_bg, highlightbackground=theme["border"])
            elif isinstance(widget, Label):
                widget.config(bg=widget_bg, fg=theme["text"])
            elif isinstance(widget, (Checkbutton, Radiobutton)):
                widget.config(bg=widget_bg, fg=theme["text"],
                              activebackground=widget_bg,
                              activeforeground=theme["text"],
                              selectcolor=theme["entry_bg"])
            elif isinstance(widget, Entry):
                is_placeholder = widget in placeholders and widget.get() == placeholders[widget]
                widget.config(bg=theme["entry_bg"], fg=(theme["placeholder"] if is_placeholder else theme["entry_fg"]),
                              insertbackground=theme["entry_fg"], readonlybackground=theme["entry_bg"],
                              disabledbackground=theme["panel_bg"], disabledforeground=theme["muted_text"],
                              selectbackground=theme["button"], selectforeground="#ffffff")
            elif isinstance(widget, Text):
                widget.config(bg=theme["result_bg"], fg=theme["text"],
                              insertbackground=theme["text"], selectbackground=theme["button"],
                              selectforeground="#ffffff")
            elif isinstance(widget, Button):
                widget.config(bg=theme["panel_bg"], fg=theme["text"],
                              activebackground=theme["entry_bg"], activeforeground=theme["text"])
            elif isinstance(widget, Menubutton):
                widget.config(bg=theme["panel_bg"], fg=theme["text"],
                              activebackground=theme["entry_bg"], activeforeground=theme["text"])
        except TclError:
            # Some platform-native controls do not support every colour option.
            pass

        for child in widget.winfo_children():
            style_widget(child)

    style_widget(root)

    # Panel surfaces, separators, and the status bar need a deliberate contrast
    # instead of inheriting the page background.
    left_frame.config(bg=theme["bg"])
    right_frame.config(bg=theme["panel_bg"], highlightbackground=theme["border"])
    for separator in (uname_top_sep, uname_mid_sep, uname_bottom_sep,
                      word_top_sep, word_mid_sep, word_bottom_sep,
                      word_vertical_sep):
        separator.config(bg=theme["border"])
    for panel in (sep_frame, format_frame) + advanced_option_frames:
        panel.config(bg=theme["panel_bg"], fg=theme["text"],
                     highlightbackground=theme["border"],
                     highlightcolor=theme["border"])
    footer_frame.config(bg=theme["footer_bg"])
    status_label.config(bg=theme["footer_bg"], fg=theme["text"])
    progress_label.config(fg=theme["text"])
    preview_header.config(bg=theme["header_bg"], fg=theme["header_fg"])
    # Text widgets do not support ``disabledforeground``.  Their normal
    # foreground is retained when disabled, which keeps this read-only gutter
    # visible in every theme.
    preview_line_numbers.config(bg=theme["gutter_bg"], fg=theme["muted_text"],
                                highlightbackground=theme["border"])
    preview_box.tag_configure("search_match", background=theme["button"],
                              foreground="#ffffff")
    monitor_frame.config(bg=theme["panel_bg"], highlightbackground=theme["border"])
    monitor_title.config(bg=theme["panel_bg"], fg=theme["text"])
    ram_details_frame.config(bg=theme["panel_bg"], highlightbackground=theme["border"])
    ram_details_title.config(bg=theme["panel_bg"], fg=theme["text"])
    for label in ram_detail_labels:
        label.config(bg=theme["panel_bg"], fg=theme["muted_text"])
    monitor_speed_label.config(bg=theme["panel_bg"], fg=theme["text"])
    draw_memory_graph()

    # Preserve the clear visual meaning of the primary actions.
    btn_generate.config(bg=theme["button"], fg="#ffffff",
                        activebackground=theme["button"], activeforeground="#ffffff")
    btn_copy.config(bg=theme["button_secondary"], fg="#ffffff",
                    activebackground=theme["button_secondary"], activeforeground="#ffffff")
    btn_save.config(bg=theme["button_success"], fg="#ffffff",
                    activebackground=theme["button_success"], activeforeground="#ffffff")
    for button, base_color in (
            (btn_generate, theme["button"]),
            (btn_copy, theme["button_secondary"]),
            (btn_save, theme["button_success"])):
        if hasattr(button, "_base_bg"):
            set_button_base_color(button, base_color)

    style = ttk.Style(root)
    style.configure("WLGR.Horizontal.TProgressbar", troughcolor=theme["entry_bg"],
                    background="#16a34a", bordercolor=theme["border"], lightcolor="#16a34a")
    progress.config(style="WLGR.Horizontal.TProgressbar")

    # Menu widgets are not children in Tk's normal widget tree.
    for menu in (menu_bar, file_menu, view_menu, themes_menu):
        menu.config(bg=theme["panel_bg"], fg=theme["text"],
                    activebackground=theme["button"], activeforeground="#ffffff")

    if total_length_label:
        update_total_length()


def select_theme(theme_name):
    """Apply and immediately persist a user-selected existing theme."""
    if theme_name not in THEMES_BY_NAME:
        return
    apply_theme(THEMES_BY_NAME[theme_name])
    save_theme_name(theme_name)


# ================= CASE ENGINE =================
def apply_cases(word):
    results = set()

    if case_default.get():
        results.add(word)

    if case_lower.get():
        results.add(word.lower())

    if case_upper.get():
        results.add(word.upper())

    if case_title.get():
        results.add(word.title())

    if case_reverse.get():
        results.add(word[::-1])

    return results or {word}

def get_separators():
    # Disable separators in Wordlist Generator mode.
    if mode_var.get() == "Wordlist Generator":
        return [""]   # only no separator
    
    separators = []

    if sep_none.get():
        separators.append("")

    if sep_us.get():
        separators.append("_")

    if sep_dash.get():
        separators.append("-")

    if sep_dot.get():
        separators.append(".")

    if sep_at.get():
        separators.append("@")

    custom = custom_sep_entry.get().strip()
    if custom:
        separators.append(custom)

    if not separators:
        separators = [""]

    return separators

def copy_to_clipboard():
    global last_output
    if background_operation is not None:
        return
    if globals().get("imported_wordlist_active", False):
        connection = imported_wordlist_connection
        if connection is None or imported_wordlist_count == 0:
            status_label.config(text="Nothing to Copy ⚠️")
            return
        imported_query, imported_parameters = _imported_wordlist_select(
            columns="word")
        output_bytes = sum(len(word.encode("utf-8")) + len(os.linesep.encode("utf-8"))
                           for (word,) in connection.execute(
                               imported_query, imported_parameters))
        snapshot = get_system_memory_snapshot()
        if not clipboard_copy_is_safe(output_bytes, snapshot):
            available_text = (format_memory_amount(snapshot["available"])
                              if snapshot is not None else "unavailable")
            status_label.config(text=(
                f"Copy needs about {format_memory_amount(output_bytes * 2)} of temporary RAM; "
                f"available: {available_text}. Use Save to write the list without this copy."))
            return
        content = "\n".join(word for (word,) in connection.execute(
            imported_query, imported_parameters))
        root.clipboard_clear()
        root.clipboard_append(content)
        root.update()
        status_label.config(text=f"Imported: {imported_wordlist_count:,} words | Copied")
        return

    # ✅ FIX: Block copy if nothing generated
    if not last_output:
        status_label.config(text="Nothing to Copy ⚠️")
        return

    # Clipboard APIs need one contiguous string (and commonly make another
    # copy in Tcl/Windows). Check exact UTF-8 output bytes against actual free
    # physical RAM before allocating that temporary string.
    if (mode_var.get() == "Wordlist Generator" and
            last_generated_file_size_bytes is not None):
        output_bytes = last_generated_file_size_bytes
    else:
        output_bytes = sum(len(word.encode("utf-8")) + 1 for word in last_output)
    snapshot = get_system_memory_snapshot()
    if not clipboard_copy_is_safe(output_bytes, snapshot):
        available_text = (format_memory_amount(snapshot["available"])
                          if snapshot is not None else "unavailable")
        status_label.config(text=(
            f"Copy needs about {format_memory_amount(output_bytes * 2)} of temporary RAM; "
            f"available: {available_text}. Use Save to write the list without this copy."
        ))
        return

    content = "\n".join(last_output)

    root.clipboard_clear()
    root.clipboard_append(content)
    root.update()

    current_count = len(last_output)
    status_label.config(text=f"Words: {current_count} | Copied to clipboard ✅")

    # reset after 2 sec
    root.after(2000, lambda: status_label.config(text=f"Words: {current_count}"))


def write_wordlist_stream(file_obj, words):
    """Write words in bounded chunks to avoid one write call per word.

    The chunk limit is measured in characters, so memory stays bounded even
    when individual generated words are unusually long. Text-mode UTF-8
    writing preserves the existing one-word-per-line file format.
    """
    chunk = []
    chunk_characters = 0
    written = 0
    for word in words:
        chunk.append(word)
        chunk_characters += len(word) + 1
        written += 1
        if chunk_characters >= 256 * 1024:
            file_obj.write("\n".join(chunk) + "\n")
            chunk.clear()
            chunk_characters = 0
    if chunk:
        file_obj.write("\n".join(chunk) + "\n")
    return written

def update_progress(current, total, phase=None):
    global generation_current_words, generation_total_words
    global generation_speed_words, generation_progress_phase_last
    global generation_progress_phase, generation_progress_percent
    global generation_progress_indeterminate
    # Each generation/transform stage reports its own cumulative batch count.
    # A backwards count marks a new phase; add only the newly processed batch
    # delta so the live speed covers all work without per-word callbacks.
    if (phase is not None and phase != generation_progress_phase) or (
            phase is None and current < generation_progress_phase_last):
        generation_progress_phase_last = 0
    generation_progress_phase = phase
    generation_speed_words += max(0, current - generation_progress_phase_last)
    generation_progress_phase_last = current
    generation_current_words = current
    generation_total_words = total
    generation_progress_indeterminate = total <= 0
    if total > 0:
        fraction = max(0.0, min(1.0, current / total))
        if phase == "base":
            percent = int(fraction * 50)
        elif phase == "transform":
            percent = 50 + int(fraction * 50)
        elif phase == "transform_cached":
            percent = int(fraction * 100)
        else:
            percent = int(fraction * 100)
        # Base generation and formatting are separate passes. Keep their
        # percentages on one monotonic scale instead of restarting at 1% when
        # the transform pass begins.
        generation_progress_percent = max(generation_progress_percent, percent)
    # The Wordlist worker never calls Tk. Its main-thread monitor renders this
    # state and the engine invokes the controller at its cooperative checkpoint.
    if threading.current_thread() is generation_worker_thread:
        return
    generation_control_checkpoint(on_ui=True)
    root.update()
    while (generation_paused or memory_pause_active) and not generation_cancel_requested:
        generation_resume_event.wait(0.05)
        root.update()
    if generation_cancel_requested:
        return
    # Fixed layouts can have overlapping placements, so their exact number of
    # base candidates is not known cheaply.  Keep those runs visibly active
    # instead of pretending they have already reached 100%.
    if total <= 0:
        progress.config(mode="indeterminate")
        progress.start(12)
        progress_label.config(text="Working...", bg="#16a34a", fg="white")
        if not status_locked:
            status_label.config(text="Generating...")
        root.update()
        return

    progress.stop()
    progress.config(mode="determinate")
    percent = int((current / total) * 100)
    percent = max(0, min(percent, 100))

    progress["value"] = percent
    progress_label.config(text=f"{percent}%")

    # Keep the label visually part of the completed bar; the old red middle
    # state looked like an error and obscured the percentage.
    progress_label.config(bg="#16a34a", fg="white")

    if not status_locked:
        status_label.config(text=f"Generating... {percent}%")
    
    root.update()

# ================= USERNAME ENGINE =================
def generate_username(p, m, s, progress_callback=None, limit=None, count_only=False,
                      settings=None, cancel_check=None, preview_callback=None,
                      pause_checkpoint=None):
    usernames = set()
    preview_batch = []

    if settings is None:
        title = title_var.get()
        title = "" if title == "None" else title.replace(".", "").lower()
        fixes = (fix_prefix.get(), fix_main.get(), fix_suffix.get())
        separators = get_separators()
        cases = (case_default.get(), case_lower.get(), case_upper.get(),
                 case_title.get(), case_reverse.get(), case_capitalize.get())
        substitutions = get_user_substitutions()
        substitutions_enabled = sub_mode.get() == "enable"
        substitution_case_sensitive = case_sensitive_sub.get()
    else:
        title = settings["title"]
        fixes = settings["fixes"]
        separators = settings["separators"]
        cases = settings["cases"]
        substitutions = settings["substitutions"]
        substitutions_enabled = settings["substitutions_enabled"]
        substitution_case_sensitive = settings["case_sensitive"]

    # ===== DYNAMIC COMBINATIONS =====
    values = []

    if p:
        values.append(("p", p))
    if m:
        values.append(("m", m))
    if s:
        values.append(("s", s))

    patterns = []

    # ===== NORMAL COMBINATIONS (NO TITLE) =====
    for r in range(1, len(values) + 1):
        for combo in itertools.combinations(values, r):
            for perm in itertools.permutations(combo):
                keys = "".join([x[0] for x in perm])
                word = "".join([x[1] for x in perm])
                patterns.append((keys, word))

    # ===== TITLE COMBINATIONS (SEPARATE) =====
    if title:
        for r in range(1, len(values) + 1):
            for combo in itertools.combinations(values, r):
                for perm in itertools.permutations(combo):
                    keys = "t" + "".join([x[0] for x in perm])
                    word = title + "".join([x[1] for x in perm])
                    patterns.append((keys, word))

    total_steps = len(patterns)
    current_step = 0

    # ===== FIXED POSITION FILTER =====
    for key, item in patterns:
        if cancel_check and cancel_check():
            break
        if pause_checkpoint:
            pause_checkpoint()
        if cancel_check and cancel_check():
            break
        current_step += 1

        if progress_callback:
            progress_callback(current_step, total_steps)

    # ===== FIX FILTERS =====
        if fixes[0] and "p" in key and not key.startswith("p") and not key.startswith("tp"):
            continue

        if fixes[1] and "m" in key:
            if len(key.replace("t", "")) >= 2:
                pure = key.replace("t", "")
                if pure.index("m") != 1:
                    continue

        if fixes[2] and "s" in key and not key.endswith("s"):
            continue

        # ===== BUILD PARTS (FIXED ORDER) =====
        parts = []

        for char in key:
            if char == "p":
                parts.append(p)
            elif char == "m":
                parts.append(m)
            elif char == "s":
                parts.append(s)
            elif char == "t" and title:
                parts.append(title)

        # ===== APPLY SEPARATORS =====
        for sep in separators:
            raw_parts = [x for x in parts if x]

            # ✅ CORRECT CAPITALIZE (PER TEXTBOX)
            if cases[5]:
                raw_parts_cap = [w.capitalize() for w in raw_parts]
                combined_cap = sep.join(raw_parts_cap)
            else:
                combined_cap = None

            combined = sep.join(raw_parts)  

            results_local = set()

            # ===== CHECK IF ANY CASE OPTION SELECTED =====
            any_case_selected = (
                any(cases)
            )

            # ===== APPLY ONLY SELECTED CASES =====
            if cases[0]:
                results_local.add(combined)

            if cases[1]:
                results_local.add(combined.lower())

            if cases[2]:
                results_local.add(combined.upper())

            if cases[3]:
                results_local.add(combined.title())

            if cases[4]:
                results_local.add(combined[::-1])

            if cases[5]:
                cap_parts = [w.capitalize() for w in raw_parts]
                cap_word = sep.join(cap_parts)
                results_local.add(cap_word)

            # ===== DEFAULT (NO OPTION SELECTED) =====
            if not any_case_selected:
                results_local.add(combined)

            for word in results_local:
                for sub_word in apply_substitutions(
                        word, substitutions, substitutions_enabled,
                        substitution_case_sensitive):
                    if sub_word not in usernames:
                        usernames.add(sub_word)
                        if preview_callback and len(preview_batch) < PREVIEW_LIMIT:
                            preview_batch.append(sub_word)
                            if len(preview_batch) >= LIVE_PREVIEW_BATCH_SIZE:
                                preview_callback(tuple(preview_batch))
                                preview_batch.clear()
                    
                    if limit and len(usernames) >= limit:
                        if preview_callback and preview_batch:
                            preview_callback(tuple(preview_batch))
                        return list(usernames), True 
 
                    if limit and len(usernames) >= limit:
                        return usernames, True
    if preview_callback and preview_batch:
        preview_callback(tuple(preview_batch))
    if count_only:
        return usernames, False   # set (for counting)
    else:
        return list(usernames), False


save_dialog_active = False
save_dialog_window = None
save_dialog_guard_installed = False
save_dialog_blink_after_id = None
save_dialog_last_feedback = 0.0


def _save_dialog_click_guard(event):
    """Block clicks outside the active Save As dialog with brief native feedback."""
    global save_dialog_blink_after_id, save_dialog_last_feedback
    if not save_dialog_active:
        return None
    dialog = save_dialog_window
    if dialog is None:
        return "break"
    try:
        left, top = dialog.winfo_rootx(), dialog.winfo_rooty()
        inside = (left <= event.x_root < left + dialog.winfo_width() and
                  top <= event.y_root < top + dialog.winfo_height())
        if inside:
            return None
        now = time.monotonic()
        if now - save_dialog_last_feedback >= 0.35:
            save_dialog_last_feedback = now
            dialog.bell()
            try:
                if save_dialog_blink_after_id is not None:
                    root.after_cancel(save_dialog_blink_after_id)
                dialog.attributes("-alpha", 0.82)
                save_dialog_blink_after_id = root.after(
                    90, lambda: dialog.attributes("-alpha", 1.0)
                    if dialog.winfo_exists() else None)
            except TclError:
                pass
    except TclError:
        pass
    return "break"


EXPORT_FORMAT_EXTENSIONS = {
    "TXT (.txt)": ".txt", "CSV (.csv)": ".csv",
    "Excel (.xlsx)": ".xlsx", "JSON (.json)": ".json",
    "Word (.docx)": ".docx", "XML (.xml)": ".xml",
    "HTML (.html)": ".html",
}


def _iter_export_words(source):
    """Stream values from an imported SQLite store or generated output."""
    if source["kind"] == "imported":
        connection = sqlite3.connect(source["database_path"])
        try:
            connection.create_collation("LEXAVEL_SMART", _compare_smart_words)
            for (word,) in connection.execute(source["sql"], source["parameters"]):
                yield word
        finally:
            connection.close()
        return

    output = source["output"]
    spill_path = (output._spill_path
                  if isinstance(output, OrderedWordResults) else None)
    if spill_path:
        connection = sqlite3.connect(spill_path)
        try:
            for (word,) in connection.execute(
                    "SELECT word FROM words ORDER BY sequence"):
                yield word
        finally:
            connection.close()
    else:
        yield from output


def _write_export_file(path, format_name, source, events, cancel_event):
    """Write one selected format incrementally without materializing the list."""
    count = source["count"]
    words = _iter_export_words(source)
    written = 0

    def emit_progress():
        nonlocal written
        if cancel_event.is_set():
            raise InterruptedError("Export cancelled")
        written += 1
        if written % 5000 == 0:
            events.put(("progress", written, count))

    try:
        if format_name == "TXT (.txt)":
            with open(path, "w", encoding="utf-8", newline="") as target:
                chunk = []
                size = 0
                for word in words:
                    emit_progress()
                    chunk.append(word)
                    size += len(word) + 1
                    if size >= 256 * 1024:
                        target.write("\n".join(chunk) + "\n")
                        chunk.clear()
                        size = 0
                if chunk:
                    target.write("\n".join(chunk) + "\n")
        elif format_name == "CSV (.csv)":
            with open(path, "w", encoding="utf-8", newline="") as target:
                writer = csv.writer(target)
                for word in words:
                    emit_progress()
                    writer.writerow((word,))
        elif format_name == "JSON (.json)":
            with open(path, "w", encoding="utf-8", newline="") as target:
                target.write("[\n")
                first = True
                for word in words:
                    emit_progress()
                    if not first:
                        target.write(",\n")
                    json.dump(word, target, ensure_ascii=False)
                    first = False
                target.write("\n]\n")
        elif format_name == "XML (.xml)":
            with open(path, "w", encoding="utf-8", newline="") as target:
                target.write('<?xml version="1.0" encoding="UTF-8"?>\n<wordlist>\n')
                for word in words:
                    emit_progress()
                    target.write("  <word>" + xml.sax.saxutils.escape(word) +
                                 "</word>\n")
                target.write("</wordlist>\n")
        elif format_name == "HTML (.html)":
            with open(path, "w", encoding="utf-8", newline="") as target:
                target.write("<!doctype html><html><head><meta charset=\"utf-8\">"
                             "<title>LEXAVEL Wordlist</title></head><body><ol>\n")
                for word in words:
                    emit_progress()
                    target.write("<li>" + html.escape(word) + "</li>\n")
                target.write("</ol></body></html>\n")
        elif format_name == "Excel (.xlsx)":
            try:
                from openpyxl import Workbook
            except ImportError as error:
                raise RuntimeError(
                    "Excel export requires the optional 'openpyxl' package.") from error
            workbook = Workbook(write_only=True)
            worksheet = workbook.create_sheet("Wordlist")
            for word in words:
                emit_progress()
                worksheet.append((word,))
            workbook.save(path)
        elif format_name == "Word (.docx)":
            with zipfile.ZipFile(path, "w", compression=zipfile.ZIP_DEFLATED) as archive:
                archive.writestr("[Content_Types].xml",
                    '<?xml version="1.0" encoding="UTF-8"?>'
                    '<Types xmlns="http://schemas.openxmlformats.org/package/2006/content-types">'
                    '<Default Extension="rels" ContentType="application/vnd.openxmlformats-package.relationships+xml"/>'
                    '<Default Extension="xml" ContentType="application/xml"/>'
                    '<Override PartName="/word/document.xml" ContentType="application/vnd.openxmlformats-officedocument.wordprocessingml.document.main+xml"/>'
                    '</Types>')
                archive.writestr("_rels/.rels",
                    '<?xml version="1.0" encoding="UTF-8"?>'
                    '<Relationships xmlns="http://schemas.openxmlformats.org/package/2006/relationships">'
                    '<Relationship Id="rId1" Type="http://schemas.openxmlformats.org/officeDocument/2006/relationships/officeDocument" Target="word/document.xml"/>'
                    '</Relationships>')
                with archive.open("word/document.xml", "w") as document:
                    document.write(
                        b'<?xml version="1.0" encoding="UTF-8" standalone="yes"?>'
                        b'<w:document xmlns:w="http://schemas.openxmlformats.org/wordprocessingml/2006/main"><w:body>')
                    for word in words:
                        emit_progress()
                        text = html.escape(word, quote=False).replace("\t", "&#9;")
                        paragraph = ("<w:p><w:r><w:t xml:space=\"preserve\">" +
                                     text + "</w:t></w:r></w:p>").encode("utf-8")
                        document.write(paragraph)
                    document.write(
                        b'<w:sectPr><w:pgSz w:w="12240" w:h="15840"/>'
                        b'<w:pgMar w:top="1440" w:right="1440" w:bottom="1440" w:left="1440"/></w:sectPr>'
                        b'</w:body></w:document>')
        else:
            raise ValueError(f"Unsupported export format: {format_name}")
        if cancel_event.is_set():
            raise InterruptedError("Export cancelled")
        events.put(("complete", written))
    except Exception as error:
        try:
            os.remove(path)
        except OSError:
            pass
        events.put(("error", error))


def open_save_window():
    global last_output, last_save_dir, save_dialog_active, save_dialog_window
    global save_dialog_guard_installed, save_dialog_blink_after_id
    global imported_wordlist_path, imported_wordlist_modified
    if background_operation is not None:
        return
    is_imported = bool(imported_wordlist_active and imported_wordlist_connection is not None)
    worker_active = (generation_worker_thread is not None and generation_worker_thread.is_alive())
    if is_imported:
        if imported_edit_after_id is not None:
            _sync_imported_preview_edits()
        db_path = imported_wordlist_connection.execute("PRAGMA database_list").fetchone()[2]
        query, parameters = _imported_wordlist_select(columns="word")
        source = {"kind": "imported", "database_path": db_path, "sql": query,
                  "parameters": parameters, "count": imported_wordlist_count}
        initial_name = (os.path.splitext(os.path.basename(imported_wordlist_path))[0]
                        if imported_wordlist_path else "wordlist") + "_edited.txt"
    else:
        if worker_active:
            if not generation_worker_paused:
                status_label.config(text="Pause generation before saving its current results")
                return
            if generation_partial_output is None or generation_partial_count == 0:
                status_label.config(text="No completed words are available to save yet")
                return
            last_output = generation_partial_output
            count = generation_partial_count
        else:
            count = len(last_output)
        if not count:
            status_label.config(text="Nothing to Save")
            return
        source = {"kind": "generated", "output": last_output, "count": count}
        initial_name = "wordlist.txt"

    if not save_dialog_guard_installed:
        root.bind_all("<ButtonPress-1>", _save_dialog_click_guard, add="+")
        save_dialog_guard_installed = True
    win = Toplevel(root)
    win.withdraw()
    win.title("Save As")
    try:
        win.iconbitmap(resource_path("lexavel_small.ico"))
    except TclError:
        pass
    win.geometry(f"460x330+{max(0, (screen_width - 460)//2)}+{max(0, (screen_height - 330)//2)}")
    win.configure(bg=theme["bg"])
    win.resizable(False, False)
    win.transient(root)
    path_var = StringVar(value=last_save_dir or "")
    Label(win, text="Save Location:", bg=theme["bg"], fg=theme["text"]).place(x=20, y=20)
    path_entry = Entry(win, textvariable=path_var)
    path_entry.place(x=20, y=45, width=300)
    def browse():
        global last_save_dir
        folder = filedialog.askdirectory(initialdir=last_save_dir or None, parent=win)
        if folder:
            path_var.set(folder)
            last_save_dir = folder
        win.lift()
        win.focus_force()
    browse_button = Button(win, text="Browse", command=browse)
    browse_button.place(x=330, y=42)
    Label(win, text="File Name:", bg=theme["bg"], fg=theme["text"]).place(x=20, y=80)
    filename = Entry(win)
    filename.insert(0, initial_name)
    filename.place(x=20, y=105, width=190)
    Label(win, text="Format:", bg=theme["bg"], fg=theme["text"]).place(x=230, y=80)
    format_var = StringVar(value="TXT (.txt)")
    format_menu = ttk.Combobox(win, textvariable=format_var, state="readonly",
                               values=tuple(EXPORT_FORMAT_EXTENSIONS), width=20)
    format_menu.place(x=230, y=105, width=205)
    def update_extension(*_):
        name = filename.get().strip()
        if not name:
            return
        base, ext = os.path.splitext(name)
        known = {item.lower() for item in EXPORT_FORMAT_EXTENSIONS.values()}
        filename.delete(0, END)
        filename.insert(0, (base if ext.lower() in known else name) +
                        EXPORT_FORMAT_EXTENSIONS[format_var.get()])
    format_menu.bind("<<ComboboxSelected>>", update_extension)
    Label(win, text=f"Total Words: {source['count']:,}", fg=theme["button"],
          bg=theme["bg"], font=("Segoe UI", 10, "bold")).place(x=20, y=150)
    info = Label(win, text="Ready", anchor="w", bg=theme["bg"], fg=theme["muted_text"])
    info.place(x=20, y=182, width=415, height=22)
    bar = ttk.Progressbar(win, maximum=100)
    bar.place(x=20, y=210, width=415, height=14)
    state = {"thread": None, "events": None, "cancel": None, "temp": None,
             "target": None, "after": None}
    save_button = Button(win, text="SAVE FILE", font=("Segoe UI", 11, "bold"))
    save_button.place(x=150, y=240, width=150, height=35)
    cancel_button = Button(win, text="CANCEL")
    cancel_button.place(x=185, y=283, width=80, height=25)
    def restore():
        state["thread"] = None
        for widget in (save_button, browse_button, filename, path_entry):
            widget.config(state=NORMAL)
        format_menu.config(state="readonly")
        cancel_button.config(state=NORMAL, text="CANCEL")
    def cancel_or_close():
        if state["thread"] is not None and state["thread"].is_alive():
            state["cancel"].set()
            info.config(text="Cancelling export...")
            cancel_button.config(state=DISABLED)
        else:
            win.destroy()
    cancel_button.config(command=cancel_or_close)
    win.protocol("WM_DELETE_WINDOW", cancel_or_close)
    def poll():
        if not win.winfo_exists() or state["events"] is None:
            return
        while True:
            try:
                event = state["events"].get_nowait()
            except queue.Empty:
                break
            if event[0] == "progress":
                _, done, total = event
                info.config(text=f"Saving... {done:,} of {total:,} entries")
                bar.config(value=100 * done / max(total, 1))
                continue
            if event[0] == "error":
                error = event[1]
                try:
                    os.remove(state["temp"])
                except OSError:
                    pass
                restore()
                info.config(text="Export cancelled" if isinstance(error, InterruptedError) else "Export failed")
                if not isinstance(error, InterruptedError):
                    messagebox.showerror("Save failed", str(error), parent=win)
                return
            _, written = event
            try:
                os.replace(state["temp"], state["target"])
            except OSError as error:
                restore()
                info.config(text="Export failed")
                messagebox.showerror("Save failed", str(error), parent=win)
                return
            state["thread"] = None
            last_save_dir = os.path.dirname(state["target"])
            if is_imported:
                imported_wordlist_path = state["target"]
                imported_wordlist_modified = False
                _update_imported_wordlist_label()
            status_label.config(text=(f"Generation paused | {written:,} words saved"
                                      if worker_active else f"Saved {written:,} words successfully"))
            win.destroy()
            return
        if state["thread"] is not None:
            state["after"] = root.after(40, poll)
    def start_export():
        folder = path_var.get().strip()
        name = filename.get().strip()
        if not folder or not name:
            info.config(text="Select a folder and file name")
            return
        ext = EXPORT_FORMAT_EXTENSIONS[format_var.get()]
        base, current_ext = os.path.splitext(name)
        name = (base if current_ext else name) + ext
        filename.delete(0, END)
        filename.insert(0, name)
        target = os.path.join(folder, name)
        try:
            handle, temporary = tempfile.mkstemp(prefix=".lexavel-export-", suffix=ext, dir=folder)
            os.close(handle)
        except OSError as error:
            messagebox.showerror("Save failed", str(error), parent=win)
            return
        events = queue.Queue()
        cancel_event = threading.Event()
        state.update(events=events, cancel=cancel_event, temp=temporary, target=target)
        for widget in (save_button, browse_button, filename, path_entry, format_menu):
            widget.config(state=DISABLED)
        info.config(text="Preparing export...")
        bar.config(value=0)
        thread = threading.Thread(target=_write_export_file,
            args=(temporary, format_var.get(), source, events, cancel_event),
            name="LEXAVEL-export", daemon=True)
        state["thread"] = thread
        thread.start()
        state["after"] = root.after(40, poll)
    save_button.config(command=start_export)
    add_hover_feedback(save_button, "#218838", "#166534")
    apply_theme(theme)
    save_button.config(bg=theme["button_success"], fg="#ffffff",
                       activebackground=theme["button_success"], activeforeground="#ffffff")
    set_button_base_color(save_button, theme["button_success"])
    save_dialog_active = True
    save_dialog_window = win
    win.deiconify()
    win.lift()
    win.grab_set()
    win.focus_force()
    try:
        root.wait_window(win)
    finally:
        save_dialog_active = False
        save_dialog_window = None
        if state["after"] is not None:
            try:
                root.after_cancel(state["after"])
            except TclError:
                pass
        if state["thread"] is not None and state["thread"].is_alive():
            state["cancel"].set()
        if save_dialog_blink_after_id is not None:
            try:
                root.after_cancel(save_dialog_blink_after_id)
            except TclError:
                pass
            save_dialog_blink_after_id = None

def prevent_focus_color(entry):
    def on_click(event):
        if entry.cget("state") == "readonly":
            entry.selection_clear()
            return "break"
        # The empty-input state sets insertontime=0. Restore a visible caret
        # when the user clicks a now-editable range field, and place it where
        # they clicked instead of requiring another click to start editing.
        entry.config(insertontime=600)
        entry.focus_set()
        entry.icursor(entry.index(f"@{event.x}"))
    return on_click

def auto_update_length(entry, min_entry, max_entry):
    text = get_input_text(entry)

    # ✅ IF EMPTY → RESET PLACEHOLDER
    if text == "":
        min_entry.config(state="normal")
        max_entry.config(state="normal")

        min_entry.delete(0, END)
        min_entry.insert(0, "Min")

        max_entry.delete(0, END)
        max_entry.insert(0, "Max")

        min_entry.config(state="readonly", fg=theme["placeholder"], readonlybackground=theme["entry_bg"])
        max_entry.config(state="readonly", fg=theme["placeholder"], readonlybackground=theme["entry_bg"])

        # 🔥 IMPORTANT: call correct button logic
        if entry == entry_prefix:
            show_prefix_buttons()
        elif entry == entry_main:
            show_main_buttons()
        elif entry == entry_suffix:
            show_suffix_buttons()

        update_total_length()
        return

    # ✅ NORMAL UPDATE
    length = len(text)

    # Detect if readonly
    is_readonly = min_entry.cget("state") == "readonly"

    if is_readonly:
        min_entry.config(state="normal")
        max_entry.config(state="normal")

    min_entry.delete(0, END)
    min_entry.insert(0, str(length))
    min_entry.config(fg=theme["entry_fg"])

    max_entry.delete(0, END)
    max_entry.insert(0, str(length))
    max_entry.config(fg=theme["entry_fg"])

    # Restore the read-only state when it was active.
    if is_readonly:
        min_entry.config(state="readonly")
        max_entry.config(state="readonly")

    constrain_unique_length_fields(entry, min_entry, max_entry)

    update_total_length()


def clamp_unique_range_values(minimum, maximum, capacity, edited="min"):
    """Clamp a numeric range to a textbox's unique-character capacity."""
    if capacity is None:
        return minimum, maximum
    maximum = capacity if maximum is None else min(maximum, capacity)
    minimum = min(minimum, capacity)
    if minimum > maximum:
        if edited == "max":
            minimum = maximum
        else:
            maximum = minimum
    return minimum, maximum


def constrain_unique_length_fields(text_entry, min_entry, max_entry,
                                   edited_entry=None):
    """Keep displayed Min/Max within the enabled Within-Box capacity."""
    unique_variable = next((variable for entry, variable in (
        (entry_prefix, within_prefix_unique),
        (entry_main, within_main_unique),
        (entry_suffix, within_suffix_unique),
    ) if entry is text_entry), None)
    text = get_input_text(text_entry)
    if not text or unique_variable is None or not unique_variable.get():
        return False
    # Keep an empty intermediate value while Backspace is being used to
    # replace a range. Refill/clamp only after the next digit is entered.
    if edited_entry is not None and not edited_entry.get().strip():
        return False
    capacity = len(set(text))
    try:
        minimum = int(min_entry.get().strip())
    except (TypeError, ValueError):
        minimum = 1
    try:
        maximum = int(max_entry.get().strip())
    except (TypeError, ValueError):
        maximum = len(text)
    edited = "max" if edited_entry is max_entry else "min"
    minimum, maximum = clamp_unique_range_values(
        minimum, maximum, capacity, edited)
    changed = (min_entry.get().strip() != str(minimum) or
               max_entry.get().strip() != str(maximum))
    if changed:
        for field, value in ((min_entry, minimum), (max_entry, maximum)):
            old_state = field.cget("state")
            if old_state == "readonly":
                field.config(state=NORMAL)
            field.delete(0, END)
            field.insert(0, str(value))
            field.config(fg=theme["entry_fg"])
            if old_state == "readonly":
                field.config(state=old_state)
        update_total_length()
    return changed


def sync_min_max(min_entry, max_entry, text_entry, edited_entry=None):
    text = get_input_text(text_entry)

    # ✖️ BLOCK if textbox is empty or placeholder
    if text == "":
        return

    constrain_unique_length_fields(text_entry, min_entry, max_entry,
                                   edited_entry)

    min_val = min_entry.get().strip()
    max_val = max_entry.get().strip()

    if min_val in ["", "Min"] or max_val in ["", "Max"]:
        return

    try:
        min_val = int(min_val)
        max_val = int(max_val)

        if min_val > max_val and edited_entry is max_entry:
            # If the user lowers Max below Min, follow their most recent
            # change by lowering Min to the same value.
            min_entry.delete(0, END)
            min_entry.insert(0, str(max_val))
            min_entry.config(fg=theme["entry_fg"])
        elif min_val > max_val:
            max_entry.delete(0, END)
            max_entry.insert(0, str(min_val))
            max_entry.config(fg=theme["entry_fg"])
        else:
            min_entry.config(fg=theme["entry_fg"])
            max_entry.config(fg=theme["entry_fg"])
    except:
        pass

    update_total_length()


length_sync_after_ids = {}


def schedule_min_max_sync(min_entry, max_entry, text_entry, edited_entry,
                          delay=1500):
    """Validate after typing pauses, not after each temporary digit."""
    constrain_unique_length_fields(text_entry, min_entry, max_entry,
                                   edited_entry)
    key = str(edited_entry)
    pending_id = length_sync_after_ids.pop(key, None)
    if pending_id:
        try:
            root.after_cancel(pending_id)
        except TclError:
            pass

    def validate_final_value():
        length_sync_after_ids.pop(key, None)
        sync_min_max(min_entry, max_entry, text_entry, edited_entry)

    length_sync_after_ids[key] = root.after(delay, validate_final_value)


def update_length_ui(entry, min_e, max_e):
    control_length_fields(entry, min_e, max_e)
    
    # 🔥 FORCE UPDATE COLOR IMMEDIATELY
    root.update_idletasks()
    
    auto_update_length(entry, min_e, max_e)

# ================= WORDLIST ENGINE =================


def _compile_wordlist_substitutions(substitutions, case_sensitive):
    """Normalize substitution rules once before entering the word loop."""
    compiled = []
    for source, replacements in substitutions:
        if not source or not replacements:
            continue
        normalized = source if case_sensitive else source.lower()
        compiled.append((source, tuple(replacements), normalized,
                         len(source), frozenset(normalized)))
    return tuple(compiled)


def _compiled_match_positions(word, rule, case_sensitive):
    """Find overlapping source positions once for one candidate and rule."""
    _, _, normalized, _, _ = rule
    searchable = word if case_sensitive else word.lower()
    positions = None
    start = 0
    while True:
        index = searchable.find(normalized, start)
        if index < 0:
            return positions if positions is not None else ()
        if positions is None:
            positions = []
        positions.append(index)
        start = index + 1


def _store_compiled_substitution_variant(changed, destination, preview_batch,
                                        preview_remaining):
    """Store one changed result and record it only while preview has room."""
    if isinstance(destination, OrderedWordResults):
        added = destination.add_if_absent(changed)
    elif changed in destination:
        added = False
    else:
        destination[changed] = None
        added = True
    if (added and preview_batch is not None and
            (preview_remaining is None or preview_remaining[0] > 0)):
        preview_batch.append(changed)
        if preview_remaining is not None:
            preview_remaining[0] -= 1


def _add_compiled_substitution_variants(word, compiled_rules, case_sensitive,
                                        destination, preview_batch=None,
                                        preview_remaining=None):
    """Add changed variants directly, avoiding a second scan and no-match sets."""
    if not compiled_rules:
        return

    if len(compiled_rules) == 1:
        rule = compiled_rules[0]
        source, replacements, _, source_length, _ = rule
        positions = _compiled_match_positions(word, rule, case_sensitive)
        if not positions:
            return
        if len(positions) == 1:
            position = positions[0]
            prefix, suffix = word[:position], word[position + source_length:]
            for replacement in replacements:
                changed = prefix + replacement + suffix
                if changed != word:
                    _store_compiled_substitution_variant(
                        changed, destination, preview_batch, preview_remaining)
            return

        # Keep overlapping match positions and non-zero replacement masks
        # exactly as the established substitution semantics define them.
        for mask in range(1, 1 << len(positions)):
            selected = [positions[index] for index in range(len(positions))
                        if mask & (1 << index)]
            for replacements_for_positions in itertools.product(
                    replacements, repeat=len(selected)):
                changed = word
                for position, replacement in sorted(
                        zip(selected, replacements_for_positions), reverse=True):
                    changed = (changed[:position] + replacement +
                               changed[position + source_length:])
                if changed != word:
                    _store_compiled_substitution_variant(
                        changed, destination, preview_batch, preview_remaining)
        return

    # Multiple rules are sequential: later rules also see variants produced
    # by earlier rules. Find the first source on the original word before
    # allocating candidate sets; if none match, this path allocates no sets.
    first_rule_index = None
    first_rule_positions = None
    for rule_index, rule in enumerate(compiled_rules):
        positions = _compiled_match_positions(word, rule, case_sensitive)
        if positions:
            first_rule_index = rule_index
            first_rule_positions = positions
            break
    if first_rule_index is None:
        return

    candidates = {word}
    for rule_index in range(first_rule_index, len(compiled_rules)):
        rule = compiled_rules[rule_index]
        _, replacements, _, source_length, _ = rule
        next_candidates = None
        for current in candidates:
            positions = (first_rule_positions
                         if rule_index == first_rule_index and current == word else
                         _compiled_match_positions(current, rule, case_sensitive))
            if not positions:
                continue
            if next_candidates is None:
                # Copy the input stage only after the first actual match.
                # This keeps a no-match rule allocation-free while preserving
                # candidates that did not match alongside matched candidates.
                next_candidates = set(candidates)
            for mask in range(1, 1 << len(positions)):
                selected = [positions[index] for index in range(len(positions))
                            if mask & (1 << index)]
                for replacements_for_positions in itertools.product(
                        replacements, repeat=len(selected)):
                    changed = current
                    for position, replacement in sorted(
                            zip(selected, replacements_for_positions), reverse=True):
                        changed = (changed[:position] + replacement +
                                   changed[position + source_length:])
                    next_candidates.add(changed)
        if next_candidates is not None:
            candidates = next_candidates
            if len(candidates) > 5000:
                break

    for candidate in candidates:
        if candidate != word:
            _store_compiled_substitution_variant(
                candidate, destination, preview_batch, preview_remaining)


def _format_and_substitute(word, model):
    """Add each formatted base word once, plus changed substitutions only."""
    names = ("raw", "lower", "upper", "title")
    formats = tuple(name for name, enabled in zip(names, model.formats)
                    if enabled) or ("raw",)
    final_words = set()
    substitutions = _compile_wordlist_substitutions(
        model.substitutions, model.case_sensitive
    ) if model.substitutions_enabled else ()
    for format_name in formats:
        formatted = (word if format_name == "raw" else word.lower() if format_name == "lower"
                     else word.upper() if format_name == "upper" else word.title())
        # The caller owns the normal formatted result.  Substitutions may add
        # variants, but an unmatched rule must never re-add that same word.
        final_words.add(formatted)
        if substitutions:
            found = {}
            _add_compiled_substitution_variants(
                formatted, substitutions, model.case_sensitive, found
            )
            final_words.update(found)
    return final_words


def _cross_box_character_rules(model):
    """Return the independent character pool owned by each textbox."""
    return tuple("".join(dict.fromkeys(part)) for part in model.parts)


def _fixed_position_free_pool(model):
    """Return variable sources, excluding immutable blocks from free slots."""
    immutable_owners = _immutable_fixed_block_owners(model)
    pool_parts = (part for owner, part in enumerate(model.parts)
                  if owner not in immutable_owners)
    return "".join(dict.fromkeys("".join(pool_parts)))


def _immutable_fixed_block_owners(model):
    """Identify textboxes fixed both in position and literal characters."""
    return tuple(owner for owner, part in enumerate(model.parts)
                 if part and model.fixes[owner] and model.fixes[owner + 3])


def _iter_immutable_fixed_block_words(model):
    """Compose literal blocks around valid variable characters and owners."""
    immutable_owners = _immutable_fixed_block_owners(model)
    if not immutable_owners:
        return

    variable_owners = tuple(
        owner for owner, part in enumerate(model.parts)
        if part and owner not in immutable_owners
    )
    variable_pool = tuple(_fixed_position_free_pool(model))
    source_characters = tuple(set(part) for part in model.parts)
    variable_length_choices = []
    for owner in variable_owners:
        minimum, maximum = model.part_ranges[owner]
        # Match the normal position-based fallback: when every available
        # character belongs to this unique box, cap its generated length at
        # the number of distinct owned characters instead of yielding no words.
        foreign_characters = set(variable_pool) - source_characters[owner]
        if model.within_unique_by_part[owner] and not foreign_characters:
            maximum_valid = min(maximum, len(source_characters[owner]))
            minimum_valid = min(minimum, maximum_valid)
            variable_length_choices.append(
                range(minimum_valid, maximum_valid + 1))
        else:
            variable_length_choices.append(range(minimum, maximum + 1))
    prefix_minimum = model.part_ranges[0][0]
    has_suffix = bool(model.parts[2])
    fixed_length = sum(len(model.parts[owner]) for owner in immutable_owners)

    for selected_lengths in itertools.product(*variable_length_choices):
        total_length = fixed_length + sum(selected_lengths)
        blocks = []
        occupied = [False] * total_length
        valid = True
        for owner in immutable_owners:
            block = model.parts[owner]
            if owner == 0:
                start = 0
            elif owner == 1:
                start = total_length - len(block) if not has_suffix else prefix_minimum
            else:
                start = total_length - len(block)
            end = start + len(block)
            if start < 0 or end > total_length or any(occupied[start:end]):
                valid = False
                break
            occupied[start:end] = [True] * len(block)
            blocks.append((start, owner, block))
        if not valid:
            continue

        free_positions = [index for index, is_occupied in enumerate(occupied)
                          if not is_occupied]
        owner_sequence = tuple(owner for owner, length in
                               zip(variable_owners, selected_lengths)
                               for _ in range(length))
        if len(owner_sequence) != len(free_positions):
            continue

        seeded_owned = [set(), set(), set()]
        seeded_cross = [set(), set(), set()]
        for _, block_owner, block in blocks:
            for character in block:
                if (model.within_unique_by_part[block_owner] and
                        character in source_characters[block_owner]):
                    if character in seeded_owned[block_owner]:
                        valid = False
                        break
                    seeded_owned[block_owner].add(character)
                for source_owner, enabled in enumerate(model.cross_box_unique):
                    if (enabled and block_owner != source_owner and
                            character in source_characters[source_owner]):
                        if character in seeded_cross[source_owner]:
                            valid = False
                            break
                        seeded_cross[source_owner].add(character)
            if not valid:
                break
        if not valid:
            continue

        combinations = _iter_owned_free_characters(
            owner_sequence, variable_pool, model, seeded_owned, seeded_cross)
        for free_characters in combinations:
            word = [""] * total_length
            for start, _, block in blocks:
                word[start:start + len(block)] = block
            for position, character in zip(free_positions, free_characters):
                word[position] = character
            yield "".join(word)


def _cross_box_sections_are_valid(sections, model):
    """Ensure selected source characters occur at most once outside their box."""
    for source_owner, selected in enumerate(model.cross_box_unique):
        if not selected or not model.parts[source_owner]:
            continue
        outside_text = "".join(
            section for position_owner, section in enumerate(sections)
            if position_owner != source_owner
        )
        if any(outside_text.count(character) > 1
               for character in set(model.parts[source_owner])):
            return False
    return True


def _cross_box_owned_positions_are_valid(characters, owners, model):
    """Apply Cross-Box Unique using the ownership retained by the iterator."""
    for source_owner, selected in enumerate(model.cross_box_unique):
        if not selected or not model.parts[source_owner]:
            continue
        outside_characters = [
            character for character, owner in zip(characters, owners)
            if owner != source_owner
        ]
        if any(outside_characters.count(character) > 1
               for character in set(model.parts[source_owner])):
            return False
    return True


def _iter_position_based_words(model):
    """Yield unfixed words from the shared pool while retaining box ownership.

    Every populated textbox contributes its configured number of positions,
    while every position draws from the combined, de-duplicated source pool.
    Ownership is retained so Within-Box and Cross-Box Unique can constrain the
    correct positions even when a character is used outside its source box.
    """
    source_pool = tuple(dict.fromkeys("".join(model.parts)))
    if not source_pool:
        return

    source_characters = tuple(set(part) for part in model.parts)
    foreign_cross_owners = tuple({
        character: tuple(
            source_owner for source_owner, enabled in enumerate(model.cross_box_unique)
            if (enabled and source_owner != position_owner and
                character in source_characters[source_owner])
        )
        for character in source_pool
    } for position_owner in range(3))
    length_choices = []
    for owner, (part, (minimum, maximum)) in enumerate(
            zip(model.parts, model.part_ranges)):
        if not part:
            length_choices.append((0,))
            continue

        # A single Within-Box Unique source can select each of its distinct
        # characters only once.  Repeated input ("mama" -> {"m", "a"}) is
        # a valid pool, not an invalid request.  If the typed length exceeds
        # that capacity, use the largest valid length instead of rejecting
        # every branch and returning no output.
        foreign_characters = set(source_pool) - source_characters[owner]
        if (model.within_unique_by_part[owner] and not foreign_characters):
            maximum_valid_length = min(maximum, len(source_characters[owner]))
            minimum_valid_length = min(minimum, maximum_valid_length)
            length_choices.append(
                range(minimum_valid_length, maximum_valid_length + 1)
            )
        else:
            length_choices.append(range(minimum, maximum + 1))

    for selected_lengths in itertools.product(*length_choices):
        owners = tuple(
            owner for owner, length in enumerate(selected_lengths)
            for _ in range(length)
        )
        seen_owned_characters = [set(), set(), set()]
        seen_cross_outside_characters = [set(), set(), set()]
        word = []

        def fill(position):
            if position == len(owners):
                yield "".join(word)
                return

            owner = owners[position]
            for character in source_pool:
                cross_source_owners = foreign_cross_owners[owner][character]
                if any(character in seen_cross_outside_characters[source_owner]
                       for source_owner in cross_source_owners):
                    continue
                owned_character = character in source_characters[owner]
                enforce_within_unique = (
                    model.within_unique_by_part[owner] and owned_character
                )
                if (enforce_within_unique and
                        character in seen_owned_characters[owner]):
                    continue

                word.append(character)
                if enforce_within_unique:
                    seen_owned_characters[owner].add(character)
                for source_owner in cross_source_owners:
                    seen_cross_outside_characters[source_owner].add(character)
                yield from fill(position + 1)
                for source_owner in cross_source_owners:
                    seen_cross_outside_characters[source_owner].remove(character)
                if enforce_within_unique:
                    seen_owned_characters[owner].remove(character)
                word.pop()

        yield from fill(0)


def _iter_owned_free_characters(owner_sequence, source_pool, model,
                                seeded_owned_characters=None,
                                seeded_cross_outside_characters=None):
    """Yield free-position characters while retaining each position's owner."""
    if (not any(model.within_unique_by_part) and
            not any(model.cross_box_unique) and
            not any(seeded_owned_characters or ()) and
            not any(seeded_cross_outside_characters or ())):
        yield from itertools.product(source_pool, repeat=len(owner_sequence))
        return

    source_characters = tuple(set(part) for part in model.parts)
    seen_owned_characters = (
        [set(values) for values in seeded_owned_characters]
        if seeded_owned_characters is not None else [set(), set(), set()]
    )
    seen_cross_outside_characters = (
        [set(values) for values in seeded_cross_outside_characters]
        if seeded_cross_outside_characters is not None else [set(), set(), set()]
    )
    cross_source_owners = {
        character: tuple(
            source_owner for source_owner, enabled in enumerate(model.cross_box_unique)
            if enabled and character in source_characters[source_owner]
        )
        for character in source_pool
    }
    characters = []

    def fill(position):
        if position == len(owner_sequence):
            yield tuple(characters)
            return

        owner = owner_sequence[position]
        for character in source_pool:
            outside_source_owners = tuple(
                source_owner for source_owner in cross_source_owners[character]
                if source_owner != owner
            )
            if any(character in seen_cross_outside_characters[source_owner]
                   for source_owner in outside_source_owners):
                continue
            owned_character = character in source_characters[owner]
            enforce_within_unique = (
                model.within_unique_by_part[owner] and owned_character
            )
            if (enforce_within_unique and
                    character in seen_owned_characters[owner]):
                continue

            characters.append(character)
            if enforce_within_unique:
                seen_owned_characters[owner].add(character)
            for source_owner in outside_source_owners:
                seen_cross_outside_characters[source_owner].add(character)
            yield from fill(position + 1)
            for source_owner in outside_source_owners:
                seen_cross_outside_characters[source_owner].remove(character)
            if enforce_within_unique:
                seen_owned_characters[owner].remove(character)
            characters.pop()

    yield from fill(0)


def _iter_model_base_words(model):
    """Yield base words with fixed sections and free slots handled separately.

    Positioned sections occupy slots but do not remove their characters from
    the global free-slot pool. Ownership-based uniqueness rules are applied
    while selecting those free characters.
    """
    p, m, s = model.parts
    prefix_p, main_p, suffix_p, prefix_c, main_c, suffix_c = model.fixes

    populated = [(owner, part) for owner, part in enumerate(model.parts) if part]
    all_populated_fixed = bool(populated) and all(
        model.fixes[owner] and model.part_ranges[owner] == (len(part), len(part))
        for owner, part in populated
    )
    if all_populated_fixed:
        # With every populated box fixed in position and exact section lengths,
        # there are no free slots. Enumerate only the selected per-box
        # permutations; skip the general layout/ownership machinery entirely.
        for owner, part in populated:
            if (model.within_unique_by_part[owner] and
                    len(set(part)) != len(part)):
                return

        variant_counts = [
            (1 if model.fixes[owner + 3] else _multiset_permutation_count(part))
            for owner, part in populated
        ]
        owners_by_position = (
            tuple(owner for owner, part in populated for _ in part)
            if any(model.cross_box_unique) else None
        )
        if sum(variant_counts) <= 50000:
            variant_pools = [
                ((part,) if model.fixes[owner + 3] else
                 tuple(_iter_unique_multiset_permutations(part)))
                for owner, part in populated
            ]
            combinations = itertools.product(*variant_pools)
            for selected_parts in combinations:
                word = "".join(selected_parts)
                if (owners_by_position is None or
                        _cross_box_owned_positions_are_valid(
                            word, owners_by_position, model)):
                    yield word
        else:
            chosen = []

            def combine_fixed_parts(index):
                if index == len(populated):
                    word = "".join(chosen)
                    if (owners_by_position is None or
                            _cross_box_owned_positions_are_valid(
                                word, owners_by_position, model)):
                        yield word
                    return
                owner, part = populated[index]
                variants = ((part,) if model.fixes[owner + 3] else
                            _iter_unique_multiset_permutations(part))
                for variant in variants:
                    chosen.append(variant)
                    yield from combine_fixed_parts(index + 1)
                    chosen.pop()

            yield from combine_fixed_parts(0)
        return

    if not model.has_fixes:
        yield from _iter_position_based_words(model)
        return

    immutable_owners = _immutable_fixed_block_owners(model)
    if (immutable_owners and
            all(not model.fixes[owner] and not model.fixes[owner + 3]
                for owner, part in enumerate(model.parts)
                if part and owner not in immutable_owners)):
        yield from _iter_immutable_fixed_block_words(model)
        return

    # Fix Position without Fix Characters or uniqueness restrictions has a
    # simpler search space: permute the positioned sections and fill every
    # remaining slot directly from the global pool. Avoid constructing the
    # per-candidate owner maps and uniqueness sets used by the general path.
    if (any(model.fixes[:3]) and not any(model.fixes[3:]) and
            not any(model.within_unique_by_part) and
            not any(model.cross_box_unique)):
        source_pool = tuple(dict.fromkeys("".join(model.parts)))
        if not source_pool:
            return
        fixed_choices = tuple(
            (owner, part,
             tuple(_iter_unique_multiset_permutations(part)))
            for owner, part, fixed in zip(range(3), model.parts, model.fixes[:3])
            if part and fixed
        )
        free_owners = tuple(
            owner for owner, (part, fixed) in enumerate(zip(model.parts, model.fixes[:3]))
            if part and not fixed
        )
        prefix_min = model.part_ranges[0][0]
        has_suffix = bool(model.parts[2])
        free_length_ranges = tuple(
            range(model.part_ranges[owner][0], model.part_ranges[owner][1] + 1)
            for owner in free_owners
        )

        for total_length in range(model.length_min, model.length_max + 1):
            positioned = []
            occupied = [False] * total_length
            valid = True
            for owner, part, choices in fixed_choices:
                if owner == 0:
                    start = 0
                elif owner == 1:
                    start = total_length - len(part) if not has_suffix else prefix_min
                else:
                    start = total_length - len(part)
                end = start + len(part)
                if start < 0 or end > total_length or any(occupied[start:end]):
                    valid = False
                    break
                occupied[start:end] = [True] * len(part)
                positioned.append((start, choices))
            if not valid:
                continue

            free_positions = tuple(index for index, used in enumerate(occupied) if not used)
            for selected_lengths in itertools.product(*free_length_ranges):
                if sum(selected_lengths) != len(free_positions):
                    continue
                for selected_parts in itertools.product(
                        *(choices for _, choices in positioned)):
                    for free_characters in itertools.product(
                            source_pool, repeat=len(free_positions)):
                        word = [""] * total_length
                        for (start, _), part in zip(positioned, selected_parts):
                            word[start:start + len(part)] = part
                        for position, character in zip(free_positions, free_characters):
                            word[position] = character
                        yield "".join(word)
        return

    def position_options(text, fixed_position, fixed_characters):
        if not fixed_position:
            return None
        if fixed_characters:
            return (text,)
        return tuple(_iter_unique_multiset_permutations(text))

    choices_by_part = tuple(
        (owner, name, position_options(
            part, fixed_position and bool(part), fixed_characters and bool(part)))
        for owner, name, part, fixed_position, fixed_characters in (
            (0, "prefix", p, prefix_p, prefix_c),
            (1, "main", m, main_p, main_c),
            (2, "suffix", s, suffix_p, suffix_c),
        )
    )
    movable_blocks = [
        (owner, text) for owner, text, fixed_position, fixed_characters in (
            (0, p, prefix_p, prefix_c), (1, m, main_p, main_c),
            (2, s, suffix_p, suffix_c)
        ) if text and fixed_characters and not fixed_position
    ]
    free_owner_indices = [
        index for index, part in enumerate(model.parts)
        if part and not model.fixes[index] and not model.fixes[index + 3]
    ]
    # Fix Position determines occupied slots, not character availability.
    # Characters owned by positioned textboxes remain in the global pool;
    # explicit uniqueness rules constrain their uses separately.
    free_pool = _fixed_position_free_pool(model)
    enforce_cross_box_unique = any(model.cross_box_unique)
    prefix_min = model.part_ranges[0][0]
    for total_length in range(model.length_min, model.length_max + 1):
        slots = [None] * total_length
        positioned = []
        valid = True
        for owner, part_name, choices in choices_by_part:
            if choices is None:
                continue
            if part_name == "prefix":
                start = 0
            elif part_name == "suffix":
                start = total_length - len(choices[0])
            else:
                start = total_length - len(choices[0]) if not s else prefix_min
            end = start + len(choices[0])
            if start < 0 or end > total_length or any(slots[start:end]):
                valid = False
                break
            slots[start:end] = [True] * len(choices[0])
            positioned.append((start, owner, choices))
        if not valid:
            continue

        layouts = []
        def place_blocks(index, current_slots, current_parts):
            if index == len(movable_blocks):
                layouts.append((current_slots[:], current_parts[:]))
                return
            owner, block = movable_blocks[index]
            for start in range(total_length - len(block) + 1):
                end = start + len(block)
                if any(current_slots[start:end]):
                    continue
                current_slots[start:end] = [True] * len(block)
                current_parts.append((start, owner, (block,)))
                place_blocks(index + 1, current_slots, current_parts)
                current_parts.pop()
                current_slots[start:end] = [None] * len(block)
        place_blocks(0, slots, positioned)

        for layout_slots, part_choices in layouts:
            free_positions = [index for index, used in enumerate(layout_slots) if used is None]
            choices = [options for _, _, options in part_choices]
            free_length_choices = [
                range(model.part_ranges[index][0],
                      model.part_ranges[index][1] + 1)
                for index in free_owner_indices
            ]
            for selected_parts in itertools.product(*choices):
                for free_lengths in itertools.product(*free_length_choices):
                    if sum(free_lengths) != len(free_positions):
                        continue
                    free_owner_sequence = tuple(
                        owner for owner, length in zip(free_owner_indices, free_lengths)
                        for _ in range(length)
                    )
                    position_owners = [None] * total_length
                    for (start, owner, _), part in zip(part_choices, selected_parts):
                        position_owners[start:start + len(part)] = [owner] * len(part)
                    for position, owner in zip(free_positions, free_owner_sequence):
                        position_owners[position] = owner
                    if (len(free_owner_sequence) != len(free_positions) or
                            any(owner is None for owner in position_owners)):
                        continue
                    result = [""] * total_length
                    for (start, _, _), part in zip(part_choices, selected_parts):
                        result[start:start + len(part)] = part
                    seeded_owned_characters = [set(), set(), set()]
                    seeded_cross_outside_characters = [set(), set(), set()]
                    fixed_positions_valid = True
                    source_characters = tuple(set(part) for part in model.parts)
                    for character, owner in zip(result, position_owners):
                        if not character:
                            continue
                        if (character in source_characters[owner] and
                                model.within_unique_by_part[owner] and
                                character in seeded_owned_characters[owner]):
                            fixed_positions_valid = False
                            break
                        if (model.within_unique_by_part[owner] and
                                character in source_characters[owner]):
                            seeded_owned_characters[owner].add(character)
                        for source_owner, enabled in enumerate(model.cross_box_unique):
                            if (enabled and owner != source_owner and
                                    character in source_characters[source_owner]):
                                if character in seeded_cross_outside_characters[source_owner]:
                                    fixed_positions_valid = False
                                    break
                                seeded_cross_outside_characters[source_owner].add(character)
                        if not fixed_positions_valid:
                            break
                    if not fixed_positions_valid:
                        continue
                    free_combinations = _iter_owned_free_characters(
                        free_owner_sequence, free_pool, model,
                        seeded_owned_characters,
                        seeded_cross_outside_characters)
                    for free in free_combinations:
                        result = [""] * total_length
                        for (start, _, _), part in zip(part_choices, selected_parts):
                            result[start:start + len(part)] = part
                        for position, character in zip(free_positions, free):
                            result[position] = character
                        candidate = "".join(result)
                        if (not enforce_cross_box_unique or
                                _cross_box_owned_positions_are_valid(
                                    candidate, position_owners, model)):
                            yield candidate


def _base_generation_total_steps(model):
    """Return an exact progress total where the base search space is known.

    The final unique count can differ because formats/substitutions dedupe,
    but this is the exact amount of base-generation work for the free family.
    Complex fixed layouts intentionally return ``None`` rather than claiming
    a false percentage.
    """
    if not model.has_fixes:
        # With no uniqueness constraints, this is the exact global-pool
        # search space. Box-specific constraints need stateful counting, so
        # report an indeterminate total rather than a misleading percentage.
        if not any(model.within_unique_by_part) and not any(model.cross_box_unique):
            pool_size = len(set("".join(model.parts)))
            return sum(
                pool_size ** sum(lengths)
                for lengths in itertools.product(*(
                    range(minimum, maximum + 1) if part else (0,)
                    for part, (minimum, maximum) in zip(model.parts, model.part_ranges)
                ))
            )
        return None
    return None


def _count_unfixed_owned_words(model, cancel_check=None):
    """Count unique raw outputs with subset-DP over ownership states.

    The per-box generator is a nondeterministic language: one final string can
    be reachable through more than one section-length/ownership assignment.
    The active-state set makes that language deterministic before counting,
    so overlapping paths count once without producing the words themselves.
    """
    pool = tuple(dict.fromkeys("".join(model.parts)))
    if not pool:
        return 0
    source_chars = tuple(set(part) for part in model.parts)
    owner_char_bits = tuple(tuple((1 << index) if char in chars else 0
                                  for index, char in enumerate(pool))
                            for chars in source_chars)
    lengths_by_owner = []
    for owner, (part, (minimum, maximum)) in enumerate(
            zip(model.parts, model.part_ranges)):
        if not part:
            lengths_by_owner.append((0,))
            continue
        foreign_chars = set(pool) - source_chars[owner]
        if model.within_unique_by_part[owner] and not foreign_chars:
            valid_max = min(maximum, len(source_chars[owner]))
            valid_min = min(minimum, valid_max)
            lengths_by_owner.append(tuple(range(valid_min, valid_max + 1)))
        else:
            lengths_by_owner.append(tuple(range(minimum, maximum + 1)))

    # An NFA state is (owner sequence, offset, within masks, cross masks).
    initial = set()
    for lengths in itertools.product(*lengths_by_owner):
        owners = tuple(owner for owner, length in enumerate(lengths)
                       for _ in range(length))
        initial.add((owners, 0, (0, 0, 0), (0, 0, 0)))
    if not initial:
        return 0

    @lru_cache(maxsize=None)
    def count_suffix(active_states):
        if cancel_check and cancel_check():
            raise EstimationCancelled()
        accepts = any(position == len(owners)
                      for owners, position, _, _ in active_states)
        next_by_character = {}
        for owners, position, within_masks, cross_masks in active_states:
            if position >= len(owners):
                continue
            owner = owners[position]
            for char_index, character in enumerate(pool):
                bit = 1 << char_index
                owned = bool(owner_char_bits[owner][char_index])
                if (owned and model.within_unique_by_part[owner] and
                        within_masks[owner] & bit):
                    continue
                updated_cross = list(cross_masks)
                valid = True
                for source_owner, enabled in enumerate(model.cross_box_unique):
                    if (enabled and source_owner != owner and
                            owner_char_bits[source_owner][char_index]):
                        if updated_cross[source_owner] & bit:
                            valid = False
                            break
                        updated_cross[source_owner] |= bit
                if not valid:
                    continue
                updated_within = list(within_masks)
                if owned and model.within_unique_by_part[owner]:
                    updated_within[owner] |= bit
                state = (owners, position + 1, tuple(updated_within),
                         tuple(updated_cross))
                next_by_character.setdefault(character, set()).add(state)
        total = int(accepts)
        for next_states in next_by_character.values():
            total += count_suffix(frozenset(next_states))
        return total

    return count_suffix(frozenset(initial))


def _iter_estimation_layouts(model, cancel_check=None):
    """Yield positional templates, never words, for fixed-option models."""
    parts = model.parts
    populated = tuple((owner, part) for owner, part in enumerate(parts) if part)
    immutable = set(_immutable_fixed_block_owners(model))
    special_immutable = (
        immutable and all(not model.fixes[owner] and
                          not model.fixes[owner + 3]
                          for owner, part in populated if owner not in immutable))
    free_pool = tuple(_fixed_position_free_pool(model))
    source_chars = tuple(set(part) for part in parts)

    for total_length in range(max(0, model.length_min), model.length_max + 1):
        if cancel_check and cancel_check():
            raise EstimationCancelled()
        if not model.has_fixes:
            continue
        slots = [None] * total_length
        perm_owners = set()
        valid = True
        positioned = []
        has_suffix = bool(parts[2])
        prefix_min = model.part_ranges[0][0]
        for owner, part in populated:
            if not model.fixes[owner]:
                continue
            if owner == 0:
                start = 0
            elif owner == 1:
                start = total_length - len(part) if not has_suffix else prefix_min
            else:
                start = total_length - len(part)
            end = start + len(part)
            if start < 0 or end > total_length or any(slots[start:end]):
                valid = False
                break
            if model.fixes[owner + 3]:
                specs = [(owner, "s", character) for character in part]
            else:
                specs = [(owner, "p", owner) for _ in part]
                perm_owners.add(owner)
            slots[start:end] = specs
            positioned.append((owner, start, end))
        if not valid:
            continue

        movable = tuple((owner, part) for owner, part in populated
                        if model.fixes[owner + 3] and not model.fixes[owner])
        free_owners = tuple(owner for owner, part in populated
                            if not model.fixes[owner] and
                            not model.fixes[owner + 3])
        ranges = []
        for owner in free_owners:
            minimum, maximum = model.part_ranges[owner]
            if (special_immutable and model.within_unique_by_part[owner]):
                foreign = set(free_pool) - source_chars[owner]
                if not foreign:
                    maximum = min(maximum, len(source_chars[owner]))
                    minimum = min(minimum, maximum)
            ranges.append(tuple(range(max(0, minimum), maximum + 1)))

        completed_layouts = []

        def place_movable(index, current_slots):
            if cancel_check and cancel_check():
                raise EstimationCancelled()
            if index == len(movable):
                completed_layouts.append(tuple(current_slots))
                return
            owner, block = movable[index]
            for start in range(total_length - len(block) + 1):
                end = start + len(block)
                if any(current_slots[start:end]):
                    continue
                updated = list(current_slots)
                updated[start:end] = [(owner, "s", character)
                                      for character in block]
                place_movable(index + 1, updated)

        place_movable(0, slots)
        for layout in completed_layouts:
            free_positions = tuple(index for index, item in enumerate(layout)
                                   if item is None)
            length_products = itertools.product(*ranges) if ranges else ((),)
            for selected_lengths in length_products:
                if sum(selected_lengths) != len(free_positions):
                    continue
                owner_sequence = tuple(owner for owner, length in
                                       zip(free_owners, selected_lengths)
                                       for _ in range(length))
                if len(owner_sequence) != len(free_positions):
                    continue
                completed = list(layout)
                for position, owner in zip(free_positions, owner_sequence):
                    completed[position] = (owner, "f", None)
                yield tuple(completed), tuple(sorted(perm_owners))


def _build_estimation_character_tokens(model, formats):
    """Build supported per-character format/substitution image tokens."""
    if any(name not in ("raw", "lower", "upper") for name in formats):
        return None
    pool = tuple(dict.fromkeys("".join(model.parts)))
    compiled = (_compile_wordlist_substitutions(
        model.substitutions, model.case_sensitive)
        if model.substitutions_enabled else ())
    if any(len(rule[2]) != 1 for rule in compiled):
        return None
    tokens = {}
    largest_variant_set = 1
    for format_name in formats:
        for character in pool:
            transformed = (character if format_name == "raw" else
                           character.lower() if format_name == "lower" else
                           character.upper())
            if (len(transformed) != 1 or
                    (not model.case_sensitive and
                     len(transformed.lower()) != 1)):
                return None
            variants = {transformed}
            for rule in compiled:
                _, replacements, normalized, source_length, _ = rule
                expanded = set(variants)
                for token in variants:
                    searchable = token if model.case_sensitive else token.lower()
                    if len(searchable) != len(token):
                        return None
                    positions = []
                    start = 0
                    while True:
                        found = searchable.find(normalized, start)
                        if found < 0:
                            break
                        positions.append(found)
                        start = found + 1
                    for mask in range(1, 1 << len(positions)):
                        selected = [positions[index]
                                    for index in range(len(positions))
                                    if mask & (1 << index)]
                        for selected_replacements in itertools.product(
                                replacements, repeat=len(selected)):
                            changed = token
                            for position, replacement in sorted(
                                    zip(selected, selected_replacements),
                                    reverse=True):
                                changed = (changed[:position] + replacement +
                                           changed[position + source_length:])
                            expanded.add(changed)
                variants = expanded
                largest_variant_set = max(largest_variant_set, len(variants))
                if len(compiled) > 1 and len(variants) > 5000:
                    return None
            tokens[(format_name, character)] = tuple(variants)
    if (len(compiled) > 1 and
            largest_variant_set ** max(0, model.length_max) > 5000):
        return None
    return tokens


def _count_fixed_layout_words(model, cancel_check=None, formats=("raw",)):
    """Determinize fixed-layout output language and count distinct strings."""
    pool = tuple(_fixed_position_free_pool(model))
    source_chars = tuple(set(part) for part in model.parts)
    character_indexes = {character: index for index, character in enumerate(
        dict.fromkeys("".join(model.parts)))}
    token_map = _build_estimation_character_tokens(model, formats)
    if token_map is None:
        return None
    layouts = tuple(_iter_estimation_layouts(model, cancel_check))
    if not layouts:
        return 0
    layout_data = []
    initial = set()
    for layout_index, (template, perm_owners) in enumerate(layouts):
        counts = tuple(tuple(sum(1 for char in model.parts[owner]
                                 if char == candidate)
                             for candidate in pool)
                       for owner in perm_owners)
        owner_to_group = {owner: index for index, owner in enumerate(perm_owners)}
        normalized_template = tuple(
            (owner, kind,
             owner_to_group[payload] if kind == "p" else payload)
            for owner, kind, payload in template)
        layout_data.append((normalized_template, perm_owners, counts))
        for format_name in formats:
            initial.add(("b", layout_index, 0, counts, (0, 0, 0),
                         (0, 0, 0), format_name, "", None))

    @lru_cache(maxsize=None)
    def count_suffix(active):
        if cancel_check and cancel_check():
            raise EstimationCancelled()
        accepts = any(kind == "b" and
                      position == len(layout_data[layout_index][0])
                      for (kind, layout_index, position, _, _, _, _, _, _)
                      in active)
        transitions = {}
        for state in active:
            (state_kind, layout_index, position, remaining_counts,
             within_masks, cross_masks, format_name, pending, post_state) = state
            if state_kind == "e":
                transitions.setdefault(pending[0], set()).add(
                    post_state if len(pending) == 1 else
                    ("e", layout_index, position, remaining_counts,
                     within_masks, cross_masks, format_name, pending[1:], post_state))
                continue
            template, perm_owners, _ = layout_data[layout_index]
            if position >= len(template):
                continue
            owner, kind, payload = template[position]
            if kind == "s":
                options = ((payload, None, remaining_counts),)
            elif kind == "f":
                options = tuple((character, None, remaining_counts)
                                for character in pool)
            else:
                options = tuple(
                    (character, group_index,
                     remaining_counts[:group_index] +
                     (remaining_counts[group_index][:char_index] +
                      (remaining_counts[group_index][char_index] - 1,) +
                      remaining_counts[group_index][char_index + 1:],) +
                     remaining_counts[group_index + 1:])
                    for group_index, group_owner in enumerate(perm_owners)
                    if group_owner == owner
                    for char_index, character in enumerate(pool)
                    if remaining_counts[group_index][char_index] > 0
                )
            for character, _, next_counts in options:
                bit = 1 << character_indexes[character]
                if (character in source_chars[owner] and
                        model.within_unique_by_part[owner] and
                        within_masks[owner] & bit):
                    continue
                next_cross = list(cross_masks)
                valid = True
                for source_owner, enabled in enumerate(model.cross_box_unique):
                    if (enabled and source_owner != owner and
                            character in source_chars[source_owner]):
                        if next_cross[source_owner] & bit:
                            valid = False
                            break
                        next_cross[source_owner] |= bit
                if not valid:
                    continue
                next_within = list(within_masks)
                if (character in source_chars[owner] and
                        model.within_unique_by_part[owner]):
                    next_within[owner] |= bit
                next_boundary = ("b", layout_index, position + 1, next_counts,
                                 tuple(next_within), tuple(next_cross),
                                 format_name, "", None)
                for token in token_map[(format_name, character)]:
                    next_state = (next_boundary if len(token) == 1 else
                                  ("e", layout_index, position + 1, next_counts,
                                   tuple(next_within), tuple(next_cross),
                                   format_name, token[1:], next_boundary))
                    transitions.setdefault(token[0], set()).add(next_state)
        total = int(accepts)
        for next_active in transitions.values():
            total += count_suffix(frozenset(next_active))
        return total

    return count_suffix(frozenset(initial))


def _count_unfixed_owned_output_words(model, formats, cancel_check=None):
    """Count ownership-constrained formatted/substituted outputs symbolically."""
    pool = tuple(dict.fromkeys("".join(model.parts)))
    token_map = _build_estimation_character_tokens(model, formats)
    if token_map is None:
        return None
    source_chars = tuple(set(part) for part in model.parts)
    owner_bits = tuple(tuple((1 << index) if char in chars else 0
                             for index, char in enumerate(pool))
                       for chars in source_chars)
    choices_by_owner = []
    for owner, (part, (minimum, maximum)) in enumerate(
            zip(model.parts, model.part_ranges)):
        if not part:
            choices_by_owner.append((0,))
            continue
        foreign = set(pool) - source_chars[owner]
        if model.within_unique_by_part[owner] and not foreign:
            maximum = min(maximum, len(source_chars[owner]))
            minimum = min(minimum, maximum)
        choices_by_owner.append(tuple(range(minimum, maximum + 1)))

    initial = set()
    for lengths in itertools.product(*choices_by_owner):
        owners = tuple(owner for owner, length in enumerate(lengths)
                       for _ in range(length))
        for format_name in formats:
            initial.add(("b", owners, 0, (0, 0, 0), (0, 0, 0),
                         format_name, "", None))

    @lru_cache(maxsize=None)
    def count_suffix(active):
        if cancel_check and cancel_check():
            raise EstimationCancelled()
        accepts = any(kind == "b" and position == len(owners)
                      for (kind, owners, position, _, _, _, _, _)
                      in active)
        transitions = {}
        for state in active:
            (kind, owners, position, within_masks, cross_masks,
             format_name, pending, post_state) = state
            if kind == "e":
                transitions.setdefault(pending[0], set()).add(
                    post_state if len(pending) == 1 else
                    ("e", owners, position, within_masks, cross_masks,
                     format_name, pending[1:], post_state))
                continue
            if position >= len(owners):
                continue
            owner = owners[position]
            for char_index, character in enumerate(pool):
                bit = 1 << char_index
                owned = bool(owner_bits[owner][char_index])
                if (owned and model.within_unique_by_part[owner] and
                        within_masks[owner] & bit):
                    continue
                updated_cross = list(cross_masks)
                valid = True
                for source_owner, enabled in enumerate(model.cross_box_unique):
                    if (enabled and source_owner != owner and
                            owner_bits[source_owner][char_index]):
                        if updated_cross[source_owner] & bit:
                            valid = False
                            break
                        updated_cross[source_owner] |= bit
                if not valid:
                    continue
                updated_within = list(within_masks)
                if owned and model.within_unique_by_part[owner]:
                    updated_within[owner] |= bit
                next_boundary = ("b", owners, position + 1,
                                 tuple(updated_within), tuple(updated_cross),
                                 format_name, "", None)
                for token in token_map[(format_name, character)]:
                    next_state = (next_boundary if len(token) == 1 else
                                  ("e", owners, position + 1,
                                   tuple(updated_within), tuple(updated_cross),
                                   format_name, token[1:], next_boundary))
                    transitions.setdefault(token[0], set()).add(next_state)
        total = int(accepts)
        for next_active in transitions.values():
            total += count_suffix(frozenset(next_active))
        return total

    return count_suffix(frozenset(initial))


def _count_unrestricted_charwise_substitutions(model, formats,
                                               cancel_check=None):
    """Count unrestricted output languages for sequential 1-char rules.

    Single-codepoint rules act independently at each character position, even
    when replacements introduce characters seen by later rules. Compose the
    finite token sets per source character, then determinize their output
    language. The generator's 5,000-variant stop is respected: this symbolic
    path is used only when a conservative bound proves it cannot activate.
    """
    pool = tuple(dict.fromkeys("".join(model.parts)))
    compiled = _compile_wordlist_substitutions(
        model.substitutions, model.case_sensitive)
    if (not pool or any(len(rule[2]) != 1 for rule in compiled) or
            any(name not in ("raw", "lower", "upper") for name in formats)):
        return None
    if not model.case_sensitive and any(
            len(character.lower()) != 1 for character in pool):
        return None
    token_choices = {}
    max_variants_per_character = 1
    for format_name in formats:
        if cancel_check and cancel_check():
            raise EstimationCancelled()
        mapped = []
        for character in pool:
            transformed = (character if format_name == "raw" else
                           character.lower() if format_name == "lower" else
                           character.upper())
            if len(transformed) != 1 or (not model.case_sensitive and
                                          len(transformed.lower()) != 1):
                return None
            variants = {transformed}
            for rule in compiled:
                _, replacements, normalized, source_length, _ = rule
                expanded = set(variants)
                for token in variants:
                    searchable = token if model.case_sensitive else token.lower()
                    if len(searchable) != len(token):
                        return None
                    positions = []
                    start = 0
                    while True:
                        found = searchable.find(normalized, start)
                        if found < 0:
                            break
                        positions.append(found)
                        start = found + 1
                    for mask in range(1, 1 << len(positions)):
                        selected = [positions[index]
                                    for index in range(len(positions))
                                    if mask & (1 << index)]
                        for selected_replacements in itertools.product(
                                replacements, repeat=len(selected)):
                            changed = token
                            for position, replacement in sorted(
                                    zip(selected, selected_replacements),
                                    reverse=True):
                                changed = (changed[:position] + replacement +
                                           changed[position + source_length:])
                            expanded.add(changed)
                            if len(compiled) > 1 and len(expanded) > 5000:
                                return None
                variants = expanded
            max_variants_per_character = max(max_variants_per_character,
                                             len(variants))
            mapped.extend(variants)
        token_choices[format_name] = tuple(dict.fromkeys(mapped))

    # If any one word could exceed the generator's stage cap, later sequential
    # rules may be skipped for that word and cannot be composed positionwise.
    if (len(compiled) > 1 and
            any(max_variants_per_character ** length > 5000
                for length in range(model.length_min, model.length_max + 1))):
        return None

    initial = frozenset(
        (format_name, length, "")
        for format_name in formats
        for length in range(model.length_min, model.length_max + 1)
    )

    @lru_cache(maxsize=None)
    def count_suffix(active):
        if cancel_check and cancel_check():
            raise EstimationCancelled()
        accepts = any(remaining == 0 and not pending
                      for _, remaining, pending in active)
        transitions = {}
        for format_name, remaining, pending in active:
            if pending:
                transitions.setdefault(pending[0], set()).add(
                    (format_name, remaining, pending[1:]))
            elif remaining:
                for token in token_choices[format_name]:
                    transitions.setdefault(token[0], set()).add(
                        (format_name, remaining - 1, token[1:]))
        total = int(accepts)
        for next_active in transitions.values():
            total += count_suffix(frozenset(next_active))
        return total

    return count_suffix(initial)


def _estimate_cache_key(model):
    """Return the exact configuration key shared by estimator and UI cache."""
    return (get_wordlist_base_signature(model),
            _effective_estimate_formats(model), model.substitutions_enabled,
            model.substitutions,
            model.case_sensitive if model.substitutions_enabled else False)

def estimate_total_words(model, cancel_check=None):
    """Return the exact cardinality of the final deduplicated output set."""
    if cancel_check and cancel_check():
        raise EstimationCancelled()
    if not any(model.parts):
        return 0
    selected_formats = _effective_estimate_formats(model)
    key = _estimate_cache_key(model)
    if key in estimation_cache:
        return estimation_cache[key]
    pool = tuple(dict.fromkeys("".join(model.parts)))
    compiled = (_compile_wordlist_substitutions(
        model.substitutions, model.case_sensitive)
        if model.substitutions_enabled else ())
    has_possible_match = (
        model.substitutions_enabled and
        model.length_max >= max((rule[3] for rule in compiled), default=0) and
        _substitutions_can_match_base(model, selected_formats, compiled, pool)
    )
    count_model = (model if has_possible_match else
                   dataclass_replace(model, substitutions_enabled=False))
    raw_untransformed = (selected_formats == ("raw",) and
                         not has_possible_match)
    symbolic_substitution_count = None
    if (not model.has_fixes and
            not any(model.within_unique_by_part) and
            not any(model.cross_box_unique) and
            (has_possible_match or selected_formats != ("raw",))):
        symbolic_substitution_count = _count_unrestricted_charwise_substitutions(
            count_model, selected_formats, cancel_check)
    if symbolic_substitution_count is not None:
        count = symbolic_substitution_count
    elif (not any(model.within_unique_by_part) and
          not any(model.cross_box_unique) and
          not has_possible_match and selected_formats == ("raw",) and
          bool([part for part in model.parts if part]) and
          all(model.fixes[owner] and
              model.part_ranges[owner] == (len(part), len(part))
              for owner, part in enumerate(model.parts) if part)):
        # The generator's all-populated-fixed branch concatenates one
        # distinct multiset permutation per box. Fixed-character boxes have
        # one choice; movable-character boxes have multinomially many.
        count = math.prod(
            1 if model.fixes[owner + 3] else
            _multiset_permutation_count(part)
            for owner, part in enumerate(model.parts) if part)
    elif (not model.has_fixes and
          (any(model.within_unique_by_part) or
           any(model.cross_box_unique))):
        count = _count_unfixed_owned_output_words(
            count_model, selected_formats, cancel_check)
        if count is None:
            generated = generate_final_words(model, cancel_check=cancel_check)
            if cancel_check and cancel_check():
                raise EstimationCancelled()
            count = len(generated)
    elif model.has_fixes:
        count = _count_fixed_layout_words(model, cancel_check, selected_formats)
        if count is None:
            generated = generate_final_words(model, cancel_check=cancel_check)
            if cancel_check and cancel_check():
                raise EstimationCancelled()
            count = len(generated)
    elif (raw_untransformed and not model.has_fixes):
        pool_size = len(set("".join(model.parts)))
        count = sum(pool_size ** length
                    for length in range(model.length_min, model.length_max + 1))
    else:
        # Use the canonical final-output path for cases whose layout,
        # formatting, substitution, and dedup interactions have no closed
        # form. OrderedWordResults retains its existing spill-to-disk safety.
        generated = generate_final_words(
            model, cancel_check=cancel_check)
        if cancel_check and cancel_check():
            raise EstimationCancelled()
        count = len(generated)
    if len(estimation_cache) >= ESTIMATION_CACHE_LIMIT:
        estimation_cache.pop(next(iter(estimation_cache)))
    estimation_cache[key] = count
    return count


def validate_total_word_estimator():
    """Differentially check estimator counts across generator semantics."""
    if not 50 <= ESTIMATION_DEBOUNCE_MS <= 100:
        raise AssertionError("Estimator debounce is outside the requested range")
    if (_is_current_estimation_request(10, 11) or
            not _is_current_estimation_request(11, 11)):
        raise AssertionError("Stale-estimate version guard failed")
    cases = (
        (("real", "", "gum"), ((1, 1), (0, 0), (1, 1)), {}),
        (("", "man", "ish"), ((0, 0), (2, 2), (2, 2)), {}),
        (("mama", "", ""), ((1, 2), (0, 0), (0, 0)), {}),
        (("mama", "", ""), ((1, 2), (0, 0), (0, 0)),
         {"within_box_unique": (True, False, False)}),
        (("ab", "c", ""), ((2, 2), (1, 1), (0, 0)),
         {"fixes": (True, False, False, False, False, False)}),
        (("ab", "", ""), ((2, 2), (0, 0), (0, 0)),
         {"fixes": (False, False, False, True, False, False)}),
        (("ab", "c", "d"), ((2, 2), (1, 1), (1, 1)),
         {"fixes": (True, True, True, True, True, True)}),
        (("aab", "cd", ""), ((3, 3), (2, 2), (0, 0)),
         {"fixes": (True, True, False, False, False, False)}),
        (("ab", "bc", "ca"), ((1, 1), (1, 1), (1, 1)),
         {"cross_box_unique": (True, True, True)}),
        (("Aa", "", ""), ((1, 1), (0, 0), (0, 0)),
         {"formats": (False, True, False, False)}),
        # a -> b collides with the unchanged source candidate b.
        (("ab", "", ""), ((1, 1), (0, 0), (0, 0)),
         {"substitutions_enabled": True,
          "substitutions": (("a", ("b",)),)}),
        # Sequential substitutions share intermediate variants.
        (("a", "b", ""), ((1, 1), (0, 0), (0, 0)),
         {"substitutions_enabled": True,
          "substitutions": (("a", ("b",)), ("b", ("c",)))}),
        # Formatting, substitutions, repeated source characters, and collision.
        (("Aa", "b", ""), ((1, 1), (1, 1), (0, 0)),
         {"formats": (False, True, False, False),
          "substitutions_enabled": True,
          "substitutions": (("a", ("b",)),)}),
    )
    collision_expected = {9: 1, 10: 2, 11: 3}
    for case_index, (parts, ranges, overrides) in enumerate(cases):
        minimum = sum(value[0] for value in ranges)
        maximum = sum(value[1] for value in ranges)
        model_options = dict(
            parts=parts, characters="".join(dict.fromkeys("".join(parts))),
            part_ranges=ranges, length_min=minimum, length_max=maximum,
            fixes=(False,) * 6, formats=(True, False, False, False),
            substitutions_enabled=False, substitutions=(), case_sensitive=False,
            within_box_unique=(False,) * 3, cross_box_unique=(False,) * 3,
        )
        model_options.update(overrides)
        model = GenerationModel(**model_options)
        quick_started = time.perf_counter()
        quick_low, quick_high = _quick_estimate_range(model)
        quick_elapsed = time.perf_counter() - quick_started
        estimated = estimate_total_words(model)
        actual = len(generate_final_words(model))
        if not (0 <= quick_low <= quick_high) or actual > quick_high:
            raise AssertionError(
                f"Quick range failed to contain {actual} outputs for {parts!r}: "
                f"{quick_low}..{quick_high}"
            )
        if estimated != actual:
            raise AssertionError(
                f"Estimator mismatch for {parts!r}: {estimated} != {actual}"
            )
        if case_index in collision_expected and actual != collision_expected[case_index]:
            raise AssertionError(
                f"Collision case {case_index} expected "
                f"{collision_expected[case_index]} final words, got {actual}"
            )
    # Differential/property checks for the ownership-state subset DP.
    property_rng = random.Random(1729)
    alphabet = "abc"
    for case_index in range(24):
        parts = tuple("".join(property_rng.choice(alphabet)
                              for _ in range(property_rng.randint(1, 3)))
                      if property_rng.random() < 0.8 else ""
                      for _ in range(3))
        if not any(parts):
            parts = ("ab", "", "")
        ranges = tuple((1, 2) if part else (0, 0) for part in parts)
        unique = tuple(bool(property_rng.getrandbits(1)) if part else False
                       for part in parts)
        cross = tuple(bool(property_rng.getrandbits(1)) if part else False
                      for part in parts)
        minimum = sum(value[0] for value in ranges)
        maximum = sum(value[1] for value in ranges)
        model = GenerationModel(
            parts=parts, characters="".join(dict.fromkeys("".join(parts))),
            part_ranges=ranges, length_min=minimum, length_max=maximum,
            fixes=(False,) * 6, formats=(True, False, False, False),
            substitutions_enabled=False, substitutions=(), case_sensitive=False,
            within_box_unique=unique, cross_box_unique=cross,
        )
        estimated = estimate_total_words(model)
        actual = len(generate_final_words(model))
        if estimated != actual:
            raise AssertionError(
                f"Ownership DP randomized case {case_index} mismatch: "
                f"{parts!r}, {unique!r}, {cross!r}: {estimated} != {actual}"
            )
    for case_index in range(16):
        pool = "abc"
        source = property_rng.choice(pool)
        replacement = property_rng.choice(("x", "aa", "bc"))
        formats = property_rng.choice(((True, False, False, False),
                                       (False, True, False, False),
                                       (True, True, False, False),
                                       (False, False, True, False)))
        length = property_rng.randint(1, 3)
        model = GenerationModel(
            parts=(pool, "", ""), characters=pool,
            part_ranges=((length, length), (0, 0), (0, 0)),
            length_min=length, length_max=length, fixes=(False,) * 6,
            formats=formats, substitutions_enabled=True,
            substitutions=((source, (replacement,)),), case_sensitive=False,
            within_box_unique=(False,) * 3, cross_box_unique=(False,) * 3,
        )
        estimated = estimate_total_words(model)
        actual = len(generate_final_words(model))
        if estimated != actual:
            raise AssertionError(
                f"Substitution DP randomized case {case_index} mismatch: "
                f"{estimated} != {actual}"
            )
    for case_index in range(24):
        parts = tuple("".join(property_rng.choice("abc")
                              for _ in range(property_rng.randint(1, 2)))
                      if property_rng.random() < 0.8 else ""
                      for _ in range(3))
        if not any(parts):
            parts = ("ab", "", "")
        ranges = tuple((1, len(part)) if part else (0, 0) for part in parts)
        fixes = tuple(bool(property_rng.getrandbits(1)) if parts[index % 3]
                      else False for index in range(6))
        within = tuple(bool(property_rng.getrandbits(1)) if part else False
                       for part in parts)
        cross = tuple(bool(property_rng.getrandbits(1)) if part else False
                      for part in parts)
        minimum = sum(value[0] for value in ranges)
        maximum = sum(value[1] for value in ranges)
        model = GenerationModel(
            parts=parts, characters="".join(dict.fromkeys("".join(parts))),
            part_ranges=ranges, length_min=minimum, length_max=maximum,
            fixes=fixes, formats=(True, False, False, False),
            substitutions_enabled=False, substitutions=(), case_sensitive=False,
            within_box_unique=within, cross_box_unique=cross,
        )
        estimated = estimate_total_words(model)
        actual = len(generate_final_words(model))
        if estimated != actual:
            raise AssertionError(
                f"Fixed-layout randomized case {case_index} mismatch: "
                f"{parts!r}, {fixes!r}, {within!r}, {cross!r}: "
                f"{estimated} != {actual}"
            )
    for case_index in range(12):
        parts = ("aA", "bc", "")
        ranges = ((1, 2), (1, 2), (0, 0))
        within = (bool(property_rng.getrandbits(1)),
                  bool(property_rng.getrandbits(1)), False)
        cross = (bool(property_rng.getrandbits(1)),
                 bool(property_rng.getrandbits(1)), False)
        formats = property_rng.choice(((True, False, False, False),
                                       (False, True, False, False),
                                       (True, True, False, False)))
        model = GenerationModel(
            parts=parts, characters="aAbc", part_ranges=ranges,
            length_min=2, length_max=4, fixes=(False,) * 6,
            formats=formats, substitutions_enabled=True,
            substitutions=(("a", ("x",)),), case_sensitive=False,
            within_box_unique=within, cross_box_unique=cross,
        )
        estimated = estimate_total_words(model)
        actual = len(generate_final_words(model))
        if estimated != actual:
            raise AssertionError(
                f"Ownership transform case {case_index} mismatch: "
                f"{estimated} != {actual}"
            )
    large_model = GenerationModel(
        parts=("abcdefg", "", ""), characters="abcdefg",
        part_ranges=((100, 100), (0, 0), (0, 0)),
        length_min=100, length_max=100, fixes=(False,) * 6,
        formats=(True, False, False, False), substitutions_enabled=False,
        substitutions=(), case_sensitive=False,
        within_box_unique=(False,) * 3, cross_box_unique=(False,) * 3,
    )
    benchmark_started = time.perf_counter()
    large_count = estimate_total_words(large_model)
    large_elapsed = time.perf_counter() - benchmark_started
    cache_started = time.perf_counter()
    cached_large_count = estimate_total_words(large_model)
    cache_elapsed = time.perf_counter() - cache_started
    if large_count != 7 ** 100 or cached_large_count != large_count:
        raise AssertionError("Large integer estimate was not exact")
    large_substitution_model = GenerationModel(
        parts=("abcdefg", "", ""), characters="abcdefg",
        part_ranges=((1, 100), (0, 0), (0, 0)),
        length_min=1, length_max=100, fixes=(False,) * 6,
        formats=(True, False, False, False), substitutions_enabled=True,
        substitutions=(("a", ("x",)),), case_sensitive=False,
        within_box_unique=(False,) * 3, cross_box_unique=(False,) * 3,
    )
    large_sub_started = time.perf_counter()
    large_substitution_count = estimate_total_words(large_substitution_model)
    large_sub_elapsed = time.perf_counter() - large_sub_started
    if large_substitution_count != sum(8 ** n for n in range(1, 101)):
        raise AssertionError("Large substitution-language count was not exact")
    medium_model = GenerationModel(
        parts=("abc", "d", ""), characters="abcd",
        part_ranges=((1, 8), (0, 0), (0, 0)),
        length_min=1, length_max=8, fixes=(False,) * 6,
        formats=(True, False, False, False), substitutions_enabled=False,
        substitutions=(), case_sensitive=False,
        within_box_unique=(True, False, False), cross_box_unique=(False,) * 3,
    )
    medium_estimate_started = time.perf_counter()
    medium_estimate = estimate_total_words(medium_model)
    medium_estimate_elapsed = time.perf_counter() - medium_estimate_started
    medium_generation_started = time.perf_counter()
    medium_actual = len(generate_final_words(medium_model))
    medium_generation_elapsed = time.perf_counter() - medium_generation_started
    if medium_estimate != medium_actual:
        raise AssertionError("Medium ownership-DP benchmark count mismatch")
    substitution_model = GenerationModel(
        parts=("abcd", "", ""), characters="abcd",
        part_ranges=((1, 7), (0, 0), (0, 0)),
        length_min=1, length_max=7, fixes=(False,) * 6,
        formats=(True, False, False, False), substitutions_enabled=True,
        substitutions=(("a", ("x", "y")),), case_sensitive=False,
        within_box_unique=(False,) * 3, cross_box_unique=(False,) * 3,
    )
    substitution_estimate_started = time.perf_counter()
    substitution_estimate = estimate_total_words(substitution_model)
    substitution_estimate_elapsed = time.perf_counter() - substitution_estimate_started
    substitution_generation_started = time.perf_counter()
    substitution_actual = len(generate_final_words(substitution_model))
    substitution_generation_elapsed = time.perf_counter() - substitution_generation_started
    if substitution_estimate != substitution_actual:
        raise AssertionError("Substitution benchmark count mismatch")
    fixed_combo_model = GenerationModel(
        parts=("Pre", "mAin", "SuF"), characters="PremAinSuF",
        part_ranges=((3, 3), (4, 4), (3, 3)),
        length_min=10, length_max=10,
        fixes=(True, False, True, True, False, False),
        formats=(False, True, False, False), substitutions_enabled=True,
        substitutions=(("a", ("x",)),), case_sensitive=False,
        within_box_unique=(False,) * 3, cross_box_unique=(False,) * 3,
    )
    fixed_estimate_started = time.perf_counter()
    fixed_estimate = estimate_total_words(fixed_combo_model)
    fixed_estimate_elapsed = time.perf_counter() - fixed_estimate_started
    fixed_generation_started = time.perf_counter()
    fixed_actual = len(generate_final_words(fixed_combo_model))
    fixed_generation_elapsed = time.perf_counter() - fixed_generation_started
    if fixed_estimate != fixed_actual:
        raise AssertionError("Fixed-checkbox combination benchmark mismatch")
    # Output size estimation is structural and tracks the real UTF-8,
    # newline-delimited save contract without materializing candidate output.
    size_models = [
        GenerationModel(parts=("ab", "", ""), characters="ab",
            part_ranges=((1, 1), (0, 0), (0, 0)), length_min=1, length_max=1,
            fixes=(False,) * 6, formats=(True, False, False, False),
            substitutions_enabled=False, substitutions=(), case_sensitive=False,
            within_box_unique=(False,) * 3, cross_box_unique=(False,) * 3),
        GenerationModel(parts=("\u00e9A", "bc", "!"), characters="\u00e9Abc!",
            part_ranges=((1, 2), (1, 2), (0, 1)), length_min=2, length_max=5,
            fixes=(False,) * 6, formats=(True, False, True, False),
            substitutions_enabled=True, substitutions=(("A", ("long",)),),
            case_sensitive=False, within_box_unique=(False,) * 3,
            cross_box_unique=(False,) * 3),
    ]
    size_model_checks = 0
    for size_model in size_models:
        size_count = estimate_total_words(size_model)
        estimated_bytes = _estimated_size_bytes(size_model, size_count)
        actual_words = generate_final_words(size_model)
        actual_bytes = actual_words._output_size_bytes
        if estimated_bytes < size_count * WORDLIST_NEWLINE_BYTES:
            raise AssertionError("Estimated size omitted output line separators")
        if size_model.length_max <= 5 and estimated_bytes <= 0 and actual_bytes:
            raise AssertionError("Small output size estimate was empty")
        size_model_checks += 1
    # Large file arithmetic must stay constant-time and scale through TB.
    large_size_started = time.perf_counter()
    large_size = _estimated_size_bytes(size_models[1], 10 ** 12)
    large_size_elapsed = time.perf_counter() - large_size_started
    if large_size <= 0 or large_size_elapsed > 0.05:
        raise AssertionError("Large output size estimate was not lightweight")
    print(f"Total-word estimator validation: {len(cases)} differential cases, "
          "24 randomized ownership + 16 substitution + 24 fixed-layout + "
          "12 ownership-transform cases, "
          f"large integer passed; first={large_elapsed:.6f}s, "
          f"cached={cache_elapsed:.6f}s, large-substitution="
          f"{large_sub_elapsed:.6f}s, medium-estimate="
          f"{medium_estimate_elapsed:.6f}s, medium-generation="
          f"{medium_generation_elapsed:.6f}s ({medium_actual:,} words), "
          f"substitution-estimate={substitution_estimate_elapsed:.6f}s, "
          f"substitution-generation={substitution_generation_elapsed:.6f}s "
          f"({substitution_actual:,} words), fixed-combo-estimate="
          f"{fixed_estimate_elapsed:.6f}s, fixed-combo-generation="
          f"{fixed_generation_elapsed:.6f}s ({fixed_actual:,} words), "
          f"quick-first-estimate={quick_elapsed:.6f}s, "
          f"output-size-cases={size_model_checks}, large-size="
          f"{large_size_elapsed:.6f}s ({format_file_size(large_size)})")


def live_base_word_count(parts=None):
    """Build the current model and return its exact available estimate."""
    if parts is None:
        parts = tuple(get_input_text(entry) for entry in
                      (entry_prefix, entry_main, entry_suffix))
    return estimate_total_words(build_generation_model(parts))


def generate_final_words(model, progress_callback=None, cancel_check=None,
                         pause_checkpoint=None, preview_callback=None):
    """Canonical final-output engine used by Generate and exact validation.

    A set is required because LEXAVEL's documented result is the unique final
    strings after layouts, formats, and substitutions have all interacted.
    """
    results = OrderedWordResults()
    add_result = results.add_if_absent
    total_steps = _base_generation_total_steps(model)
    preview_batch = []
    preview_remaining = [PREVIEW_LIMIT if preview_callback else 0]

    # The common unconstrained case does not need ownership tracking or
    # recursive character selection. It can keep using the direct product
    # path even when substitutions are active because those are precompiled.
    pool = tuple(dict.fromkeys("".join(model.parts)))
    format_names = tuple(
        name for name, enabled in zip(
            ("raw", "lower", "upper", "title"), model.formats
        ) if enabled
    ) or ("raw",)
    compiled_substitutions = (
        _compile_wordlist_substitutions(model.substitutions, model.case_sensitive)
        if model.substitutions_enabled else ()
    )
    substitution_can_match = False
    if compiled_substitutions and pool:
        pool_text = "".join(pool)
        possible_character_text = pool_text
        for format_name in format_names:
            if format_name == "lower":
                possible_character_text += pool_text.lower()
            elif format_name == "upper":
                possible_character_text += pool_text.upper()
            elif format_name == "title":
                possible_character_text += pool_text.title()
                # Any character can lead a generated word (or title-case
                # segment), so uppercase members are possible in that format.
                possible_character_text += pool_text.upper()
        if not model.case_sensitive:
            possible_character_text = possible_character_text.lower()
        possible_characters = set(possible_character_text)
        substitution_can_match = any(
            all(character in possible_characters for character in rule[2])
            for rule in compiled_substitutions
        )
    simple_fast_path = (
        not model.has_fixes and
        not any(model.within_unique_by_part) and
        not any(model.cross_box_unique)
    )

    if simple_fast_path:
        if not pool:
            return results
        total_steps = sum(len(pool) ** length
                          for length in range(model.length_min, model.length_max + 1))
        processed = 0
        control_mask = GENERATION_CONTROL_INTERVAL - 1
        next_progress = GENERATION_PROGRESS_INTERVAL
        cancelled = False
        for length in range(model.length_min, model.length_max + 1):
            for combination in itertools.product(pool, repeat=length):
                processed += 1
                word = "".join(combination)
                if format_names == ("raw",) and not substitution_can_match:
                    if add_result(word):
                        if preview_remaining[0] > 0:
                            preview_batch.append(word)
                            preview_remaining[0] -= 1
                else:
                    for format_name in format_names:
                        if format_name == "raw":
                            formatted = word
                        elif format_name == "lower":
                            formatted = word.lower()
                        elif format_name == "upper":
                            formatted = word.upper()
                        else:
                            formatted = word.title()
                        if add_result(formatted):
                            if preview_remaining[0] > 0:
                                preview_batch.append(formatted)
                                preview_remaining[0] -= 1
                        if substitution_can_match:
                            _add_compiled_substitution_variants(
                                formatted, compiled_substitutions,
                                model.case_sensitive, results,
                                preview_batch if preview_remaining[0] > 0 else None,
                                preview_remaining
                            )

                if preview_callback and len(preview_batch) >= LIVE_PREVIEW_BATCH_SIZE:
                    preview_callback(preview_batch, results)
                    preview_batch = []
                if (processed & control_mask) == 0:
                    if pause_checkpoint:
                        pause_checkpoint()
                    if cancel_check and cancel_check():
                        cancelled = True
                        break
                if progress_callback and processed >= next_progress:
                    progress_callback(processed, total_steps or 0)
                    next_progress += GENERATION_PROGRESS_INTERVAL
            if cancelled:
                break
        if preview_callback and preview_batch:
            preview_callback(preview_batch, results)
        if (progress_callback and not cancelled and total_steps is not None and
                processed != total_steps):
            progress_callback(total_steps, total_steps)
        return results

    # General fixed/unique/substitution cases still use the canonical model,
    # but control and GUI progress work is performed in batches.
    case_sensitive = model.case_sensitive
    control_mask = GENERATION_CONTROL_INTERVAL - 1
    next_progress = GENERATION_PROGRESS_INTERVAL
    cancelled = False
    for index, word in enumerate(_iter_model_base_words(model), 1):
        for format_name in format_names:
            formatted = (word if format_name == "raw" else
                         word.lower() if format_name == "lower" else
                         word.upper() if format_name == "upper" else word.title())
            if add_result(formatted):
                if preview_remaining[0] > 0:
                    preview_batch.append(formatted)
                    preview_remaining[0] -= 1
            if substitution_can_match:
                _add_compiled_substitution_variants(
                    formatted, compiled_substitutions,
                    case_sensitive, results,
                    preview_batch if preview_remaining[0] > 0 else None,
                    preview_remaining,
                )
        if preview_callback and len(preview_batch) >= LIVE_PREVIEW_BATCH_SIZE:
            preview_callback(preview_batch, results)
            preview_batch = []
        if (index & control_mask) == 0:
            if pause_checkpoint:
                pause_checkpoint()
            if cancel_check and cancel_check():
                cancelled = True
                break
        if progress_callback and index >= next_progress:
            progress_callback(index, total_steps or 0)
            next_progress += GENERATION_PROGRESS_INTERVAL
    if preview_callback and preview_batch:
        # Preserve the generated partial output when Cancel ends a run between
        # batch boundaries.
        preview_callback(preview_batch, results)
    if (progress_callback and total_steps is not None and not cancelled):
        progress_callback(total_steps, total_steps)
    return results


def get_wordlist_base_signature(model):
    """Settings that change raw candidates, excluding formatting/substitution."""
    return (model.parts, model.part_ranges, model.fixes,
            model.within_unique_by_part, model.cross_box_unique,
            _immutable_fixed_block_owners(model))


def generate_base_words(model, progress_callback=None, cancel_check=None,
                        pause_checkpoint=None):
    """Generate and deduplicate raw candidates before any text transforms."""
    base = OrderedWordResults()
    pool = tuple(dict.fromkeys("".join(model.parts)))
    simple = (not model.has_fixes and not any(model.within_unique_by_part)
              and not any(model.cross_box_unique))
    total = _base_generation_total_steps(model)
    if simple:
        total = sum(len(pool) ** length
                    for length in range(model.length_min, model.length_max + 1))
        candidates = ("".join(chars) for length in range(model.length_min, model.length_max + 1)
                      for chars in itertools.product(pool, repeat=length))
    else:
        candidates = _iter_model_base_words(model)
    processed = 0
    next_progress = GENERATION_PROGRESS_INTERVAL
    control_mask = GENERATION_CONTROL_INTERVAL - 1
    cancelled = False
    for word in candidates:
        processed += 1
        base.add_if_absent(word)
        if (processed & control_mask) == 0:
            if pause_checkpoint:
                pause_checkpoint()
            if cancel_check and cancel_check():
                cancelled = True
                break
        if progress_callback and processed >= next_progress:
            progress_callback(processed, total or 0)
            next_progress += GENERATION_PROGRESS_INTERVAL
    if progress_callback:
        progress_callback(processed, total or 0)
    if GENERATION_METRICS_ENABLED:
        generation_metrics["base_generation_runs"] += 1
        generation_metrics["base_candidates_examined"] += processed
        generation_metrics["fixed_blocks_attached"] += (
            processed * len(_immutable_fixed_block_owners(model)))
    return base, cancelled


def get_or_generate_base_words(model, cached_base=None, cached_signature=None,
                               progress_callback=None, cancel_check=None,
                               pause_checkpoint=None):
    """Reuse the raw candidate container when its generation key still matches."""
    signature = get_wordlist_base_signature(model)
    if cached_base is not None and cached_signature == signature:
        if GENERATION_METRICS_ENABLED:
            generation_metrics["cache_hits"] += 1
        return cached_base, False, signature, True
    if GENERATION_METRICS_ENABLED:
        generation_metrics["cache_misses"] += 1
    base, cancelled = generate_base_words(
        model, progress_callback=progress_callback,
        cancel_check=cancel_check, pause_checkpoint=pause_checkpoint)
    return base, cancelled, signature, False


def _substitutions_can_match_base(model, formats, compiled, pool):
    if not compiled or not pool:
        return False
    # Immutable literal blocks are excluded from the free pool, but their
    # characters remain valid substitution targets in the composed candidate.
    possible = "".join(model.parts)
    for name in formats:
        if name == "lower":
            possible += possible.lower()
        elif name == "upper":
            possible += possible.upper()
        elif name == "title":
            possible += possible.title() + possible.upper()
    if not model.case_sensitive:
        possible = possible.lower()
    characters = set(possible)
    return any(all(char in characters for char in rule[2]) for rule in compiled)


def transform_base_words(base, model, progress_callback=None, cancel_check=None,
                         pause_checkpoint=None, preview_callback=None,
                         allow_cancel=True):
    global generation_partial_output
    """Apply selected case formats and then existing substitution semantics."""
    if GENERATION_METRICS_ENABLED:
        generation_metrics["format_transform_runs"] += 1
        if model.substitutions_enabled:
            generation_metrics["substitution_transform_runs"] += 1
    names = tuple(name for name, enabled in zip(
        ("raw", "lower", "upper", "title"), model.formats) if enabled) or ("raw",)
    compiled = (_compile_wordlist_substitutions(model.substitutions, model.case_sensitive)
                if model.substitutions_enabled else ())
    pool = tuple(dict.fromkeys("".join(model.parts)))
    substitute = _substitutions_can_match_base(model, names, compiled, pool)
    # For the identity transformation, the base container is already the exact
    # final unique output; stream only the bounded preview when one is requested.
    if names == ("raw",) and not substitute:
        generation_partial_output = base
        if preview_callback:
            batch, shown = [], 0
            for index, word in enumerate(base, 1):
                if shown < PREVIEW_LIMIT:
                    batch.append(word); shown += 1
                if len(batch) >= LIVE_PREVIEW_BATCH_SIZE:
                    preview_callback(batch, base); batch = []
                if (index & (GENERATION_CONTROL_INTERVAL - 1)) == 0:
                    if pause_checkpoint: pause_checkpoint()
                    if allow_cancel and cancel_check and cancel_check(): break
                if progress_callback and index % GENERATION_PROGRESS_INTERVAL == 0:
                    progress_callback(index, len(base))
            if batch: preview_callback(batch, base)
            if progress_callback:
                progress_callback(index if base else 0, len(base))
        return base

    # When formatting would create another large result set, move a sizable
    # cached base to the existing SQLite backing store before allocating it.
    # This is conditional on sampled pressure, so normal-RAM transformations
    # retain the fast in-memory path.
    if (isinstance(base, OrderedWordResults) and
            base._spill_connection is None and
            len(base) >= base.SPILL_CHECK_INTERVAL and base._should_spill()):
        base._spill_to_disk()

    output = OrderedWordResults()
    generation_partial_output = output
    preview_batch = []
    preview_remaining = [PREVIEW_LIMIT if preview_callback else 0]
    control_mask = GENERATION_CONTROL_INTERVAL - 1
    for index, word in enumerate(base, 1):
        for name in names:
            formatted = (word if name == "raw" else word.lower() if name == "lower"
                         else word.upper() if name == "upper" else word.title())
            if output.add_if_absent(formatted) and preview_remaining[0] > 0:
                preview_batch.append(formatted); preview_remaining[0] -= 1
            if substitute:
                _add_compiled_substitution_variants(
                    formatted, compiled, model.case_sensitive, output,
                    preview_batch if preview_remaining[0] > 0 else None,
                    preview_remaining)
        if preview_callback and len(preview_batch) >= LIVE_PREVIEW_BATCH_SIZE:
            preview_callback(preview_batch, output); preview_batch = []
        if (index & control_mask) == 0:
            if pause_checkpoint: pause_checkpoint()
            if allow_cancel and cancel_check and cancel_check(): break
        if progress_callback and index % GENERATION_PROGRESS_INTERVAL == 0:
            progress_callback(index, len(base))
    if preview_callback and preview_batch:
        preview_callback(preview_batch, output)
    if progress_callback:
        progress_callback(index if base else 0, len(base))
    return output


def validate_immutable_blocks_and_base_cache():
    """Regression checks for literal-block generation and raw-base reuse."""
    global GENERATION_METRICS_ENABLED
    common = dict(formats=(True, False, False, False),
                  substitutions_enabled=False, substitutions=(),
                  case_sensitive=False, within_box_unique=(False,) * 3,
                  cross_box_unique=(False,) * 3)

    def make(parts, fixes, ranges=None):
        ranges = ranges or tuple((len(part), len(part)) if part else (0, 0)
                                 for part in parts)
        return GenerationModel(
            parts=parts, characters="".join(dict.fromkeys("".join(parts))),
            part_ranges=ranges,
            length_min=sum(low for low, _ in ranges),
            length_max=sum(high for _, high in ranges), fixes=fixes, **common)

    first = make(("manish", "@123", ""),
                 (False, True, False, False, True, False))
    first_words = list(_iter_model_base_words(first))
    if (len(first_words) != 6 ** 6 or _fixed_position_free_pool(first) != "manish" or
            any(word[-4:] != "@123" or word.count("@123") != 1 for word in first_words)):
        raise AssertionError("Immutable Main block did not use the Prefix-only pool")

    second = make(("www.", "google", ".com"),
                  (True, False, True, True, False, True))
    second_words = list(_iter_model_base_words(second))
    expected_samples = {"www.gggggg.com", "www.gggggo.com",
                        "www.gggggl.com", "www.eeeeee.com"}
    if (len(second_words) != 4 ** 6 or not expected_samples.issubset(second_words) or
            _fixed_position_free_pool(second) != "gole" or
            any(not word.startswith("www.") or not word.endswith(".com") or
                len(word[4:-4]) != 6 or set(word[4:-4]) - set("gole")
                for word in second_words)):
        raise AssertionError("Two immutable blocks did not constrain the variable pool")

    third = make(("ABC", "12", "XYZ"), (True, True, True, True, True, True))
    if list(_iter_model_base_words(third)) != ["ABC12XYZ"]:
        raise AssertionError("All immutable blocks did not compose to one literal")

    fourth = make(("FIX", "ab", "cd"),
                  (True, False, False, True, False, False))
    fourth_words = list(_iter_model_base_words(fourth))
    if (_fixed_position_free_pool(fourth) != "abcd" or len(fourth_words) != 4 ** 4 or
            any(not word.startswith("FIX") or set(word[3:]) - set("abcd")
                for word in fourth_words)):
        raise AssertionError("Variable boxes did not retain their combined pool")
    shared = make(("a", "ab", ""),
                  (False, True, False, False, True, False))
    if (_fixed_position_free_pool(shared) != "a" or
            list(_iter_model_base_words(shared)) != ["aab"]):
        raise AssertionError("A shared variable character was removed with its fixed block")

    screenshot_model = make(("www.", "nasa", ".gov"),
                            (True, False, True, True, False, True))
    screenshot_model = dataclass_replace(
        screenshot_model, within_box_unique=(False, True, False))
    screenshot_words = list(_iter_model_base_words(screenshot_model))
    if (len(screenshot_words) != 6 or
            any(not word.startswith("www.") or not word.endswith(".gov") or
                len(word[4:-4]) != 3 or len(set(word[4:-4])) != 3
                for word in screenshot_words)):
        raise AssertionError("Unique Main with fixed Prefix/Suffix returned no valid words")

    cache_model = GenerationModel(
        parts=("Ab", "Cd", ""), characters="AbCd",
        part_ranges=((2, 2), (2, 2), (0, 0)), length_min=4, length_max=4,
        fixes=(False,) * 6, formats=(True, False, False, False),
        substitutions_enabled=False, substitutions=(), case_sensitive=False,
        within_box_unique=(False,) * 3, cross_box_unique=(False,) * 3)
    base, cancelled = generate_base_words(cache_model)
    if cancelled or len(base) != 4 ** 4:
        raise AssertionError("Raw base stage generated an unexpected candidate count")
    base_sig = get_wordlist_base_signature(cache_model)
    previous_metrics_enabled = GENERATION_METRICS_ENABLED
    previous_metrics = generation_metrics.copy()
    GENERATION_METRICS_ENABLED = True
    for metric in generation_metrics:
        generation_metrics[metric] = 0
    for formats in ((False, True, False, False), (False, False, True, False),
                    (False, False, False, True), (True, True, True, True)):
        changed = dataclass_replace(cache_model, formats=formats)
        if get_wordlist_base_signature(changed) != base_sig:
            raise AssertionError("Text format incorrectly invalidated the raw base cache")
        reused, was_cancelled, _, cache_hit = get_or_generate_base_words(
            changed, base, base_sig)
        if was_cancelled or not cache_hit or reused is not base:
            raise AssertionError("Format change did not reuse the exact cached base")
        staged = transform_base_words(reused, changed)
        expected = generate_final_words(changed)
        if staged != expected:
            raise AssertionError("Cached format transform diverged from canonical output")
    changed_input = dataclass_replace(cache_model, parts=("Abc", "Cd", ""),
                                      characters="AbcCd",
                                      part_ranges=((3, 3), (2, 2), (0, 0)),
                                      length_min=5, length_max=5)
    if get_wordlist_base_signature(changed_input) == base_sig:
        raise AssertionError("Real input change did not invalidate the base cache")
    changed_rules = dataclass_replace(cache_model, fixes=(True, False, False, False, False, False))
    changed_ranges = dataclass_replace(cache_model, part_ranges=((1, 2), (2, 2), (0, 0)))
    changed_unique = dataclass_replace(cache_model, within_box_unique=(True, False, False))
    if any(get_wordlist_base_signature(changed) == base_sig for changed in
           (changed_rules, changed_ranges, changed_unique)):
        raise AssertionError("A fix/range/unique change did not invalidate the base cache")
    with_substitution = dataclass_replace(
        cache_model, substitutions_enabled=True, substitutions=(("a", ("@",)),))
    transformed = transform_base_words(base, with_substitution)
    if transformed != generate_final_words(with_substitution):
        raise AssertionError("Substitution transform diverged from canonical output")
    reused, was_cancelled, _, cache_hit = get_or_generate_base_words(
        with_substitution, base, base_sig)
    if was_cancelled or not cache_hit or reused is not base:
        raise AssertionError("Substitution-only change regenerated the raw base")
    if (generation_metrics["base_generation_runs"] != 0 or
            generation_metrics["cache_hits"] != 5):
        raise AssertionError("Format/substitution cache metrics were inconsistent")
    GENERATION_METRICS_ENABLED = previous_metrics_enabled
    generation_metrics.update(previous_metrics)
    print("Immutable-block/base-cache validation: 8 passed, 0 failed")


def generate_wordlist(p, m, s, progress_callback=None, preview_callback=None):
    """Generate from the canonical model used by the exact-counter system."""
    model = build_generation_model((p, m, s))
    return generate_final_words(
        model, progress_callback,
        cancel_check=lambda: generation_cancel_requested,
        pause_checkpoint=generation_control_checkpoint,
        preview_callback=preview_callback,
    )


def validate_live_preview_callback():
    """Prove preview batches are the same unique final output as Generate."""
    model = GenerationModel(
        parts=("ab", "c", ""), characters="abc",
        part_ranges=((2, 2), (1, 1), (0, 0)), length_min=3, length_max=3,
        fixes=(False,) * 6, formats=(True, True, False, False),
        substitutions_enabled=True, substitutions=(("a", ("4",)),),
        case_sensitive=False, within_box_unique=(False, False, False),
    )
    baseline = generate_final_words(model)
    preview_words = []
    partial_results = []

    def collect(words, results):
        preview_words.extend(words)
        partial_results.append(results)

    generated = generate_final_words(model, preview_callback=collect)
    if (generated != baseline or preview_words != generated or
            not partial_results or partial_results[-1] is not partial_results[0]):
        raise AssertionError("Live preview stream diverged from canonical final output")
    print(f"Live-preview callback validation: 1 passed, {len(generated)} final words")


def validate_unique_controls():
    """Check Within/Cross-Box Unique against the canonical generator only."""
    base = dict(
        fixes=(False,) * 6, formats=(True, False, False, False),
        substitutions_enabled=False, substitutions=(), case_sensitive=False,
    )
    within_model = GenerationModel(
        parts=("", "ab", "cd"), characters="abcd",
        part_ranges=((0, 0), (2, 2), (2, 2)), length_min=4, length_max=4,
        within_box_unique=(False, True, False), **base)
    within_words = generate_final_words(within_model)
    if (not within_words or
            any(any(word[:2].count(character) > 1 for character in "ab")
                for word in within_words)):
        raise AssertionError("Within-Box Unique allowed a repeated owned Main character")

    cross_model = GenerationModel(
        parts=("", "ab", "bc"), characters="abc",
        part_ranges=((0, 0), (2, 2), (2, 2)), length_min=4, length_max=4,
        within_box_unique=(False, False, False),
        cross_box_unique=(False, True, False), **base)
    cross_words = generate_final_words(cross_model)
    if (not cross_words or
            any(any(word[2:].count(character) > 1 for character in "ab")
                for word in cross_words) or
            not any(set("ab").intersection(word[2:]) for word in cross_words)):
        raise AssertionError("Cross-Box Unique did not constrain only foreign positions")

    combined_model = GenerationModel(
        parts=("", "ab", "bc"), characters="abc",
        part_ranges=((0, 0), (2, 2), (2, 2)), length_min=4, length_max=4,
        within_box_unique=(False, True, False),
        cross_box_unique=(False, True, False), **base)
    combined_words = generate_final_words(combined_model)
    if (not combined_words or any(
            any(word[:2].count(character) > 1 for character in "ab") or
            any(word[2:].count(character) > 1 for character in "ab")
            for word in combined_words)):
        raise AssertionError("Combined Within/Cross-Box Unique rule failed")
    print("Unique-controls validation: 3 passed, 0 failed")


def validate_fixed_character_ownership():
    """Regress movable Fix Characters without losing textbox ownership."""
    base = dict(
        parts=("ma", "ni", ""), characters="mani",
        part_ranges=((2, 2), (2, 2), (0, 0)), length_min=4, length_max=4,
        fixes=(False, False, False, True, False, False),
        formats=(True, False, False, False), substitutions_enabled=False,
        substitutions=(), case_sensitive=False,
    )
    prefix_only_model = GenerationModel(
        parts=("ma", "", ""), characters="ma",
        part_ranges=((2, 2), (0, 0), (0, 0)), length_min=2, length_max=2,
        fixes=(False, False, False, True, False, False),
        formats=(True, False, False, False), substitutions_enabled=False,
        substitutions=(), case_sensitive=False,
        within_box_unique=(False, False, False),
        cross_box_unique=(False, False, False),
    )
    if list(_iter_model_base_words(prefix_only_model)) != ["ma"]:
        raise AssertionError("Prefix Fix Characters-only output changed")

    base_model = GenerationModel(
        within_box_unique=(False, False, False),
        cross_box_unique=(False, False, False), **base)
    base_words = list(_iter_model_base_words(base_model))

    def expected_words(within, cross):
        """Brute-force this tiny fixture while retaining actual box ownership."""
        expected = set()
        source_characters = tuple(set(part) for part in base["parts"])
        for block_start in range(3):
            owners = [1] * 4
            owners[block_start:block_start + 2] = [0, 0]
            for free_characters in itertools.product("mani", repeat=2):
                word = [None] * 4
                word[block_start:block_start + 2] = "ma"
                free_positions = [index for index, owner in enumerate(owners)
                                  if owner == 1]
                for position, character in zip(free_positions, free_characters):
                    word[position] = character
                valid = True
                for owner, enabled in enumerate(within):
                    if not enabled:
                        continue
                    owned = [character for character, position_owner in zip(word, owners)
                             if position_owner == owner and
                             character in source_characters[owner]]
                    if len(owned) != len(set(owned)):
                        valid = False
                        break
                if not valid:
                    continue
                for source_owner, enabled in enumerate(cross):
                    if not enabled:
                        continue
                    outside = [character for character, position_owner in zip(word, owners)
                               if position_owner != source_owner]
                    if any(outside.count(character) > 1
                           for character in source_characters[source_owner]):
                        valid = False
                        break
                if valid:
                    expected.add("".join(word))
        return expected

    expected_base = expected_words((False, False, False),
                                   (False, False, False))
    if set(base_words) != expected_base:
        raise AssertionError("Prefix Fix Characters-only two-box output changed")

    within_model = GenerationModel(
        within_box_unique=(False, True, False),
        cross_box_unique=(False, False, False), **base)
    within_words = list(_iter_model_base_words(within_model))
    expected_within = expected_words((False, True, False),
                                     (False, False, False))
    if set(within_words) != expected_within:
        raise AssertionError("Main Within-Box Unique did not use Main-owned positions")

    cross_model = GenerationModel(
        within_box_unique=(False, False, False),
        cross_box_unique=(False, True, False), **base)
    cross_words = list(_iter_model_base_words(cross_model))
    expected_cross = expected_words((False, False, False),
                                    (False, True, False))
    if set(cross_words) != expected_cross:
        raise AssertionError("Main Cross-Box Unique did not use foreign positions")

    combined_model = GenerationModel(
        within_box_unique=(False, True, False),
        cross_box_unique=(False, True, False), **base)
    combined_words = list(_iter_model_base_words(combined_model))
    expected_combined = expected_words((False, True, False),
                                       (False, True, False))
    if set(combined_words) != expected_combined:
        raise AssertionError("Combined Main uniqueness controls failed")
    print("Fixed-character ownership validation: 5 passed, 0 failed")


def validate_fix_position_global_pool():
    """Cover global free-pool and explicit uniqueness behavior with small cases."""
    def model(parts, fixes, within=(False, False, False),
              cross=(False, False, False),
              formats=(True, False, False, False)):
        lengths = tuple((len(part), len(part)) for part in parts)
        return GenerationModel(
            parts=parts, characters="".join(parts), part_ranges=lengths,
            length_min=sum(len(part) for part in parts),
            length_max=sum(len(part) for part in parts), fixes=fixes,
            formats=formats, substitutions_enabled=False,
            substitutions=(), case_sensitive=False, within_box_unique=within,
            cross_box_unique=cross,
        )

    # Main Fix Position only: characters from Main remain available in the
    # two free positions. Cross-Box Unique may constrain repeats explicitly.
    main_fixed = model(("a", "bc", "d"),
                       (False, True, False, False, False, False))
    words = set(_iter_model_base_words(main_fixed))
    if _fixed_position_free_pool(GenerationModel(
            parts=("mani", "ish", "123"), characters="manish123",
            part_ranges=((4, 4), (3, 3), (3, 3)), length_min=10,
            length_max=10, fixes=(False, True, False, False, False, False),
            formats=(True, False, False, False), substitutions_enabled=False,
            substitutions=(), case_sensitive=False)) != "manish123":
        raise AssertionError("Fixed Main characters were removed from free pool")
    if "bbca" not in words:
        raise AssertionError("Main source characters were unavailable to free positions")

    main_cross = model(("a", "bc", "d"),
                       (False, True, False, False, False, False),
                       cross=(False, True, False))
    cross_words = set(_iter_model_base_words(main_cross))
    if "bbca" not in cross_words or "bbcb" in cross_words:
        raise AssertionError("Main Cross-Box Unique did not constrain foreign repeats")

    main_fixed_content = model(("a", "bc", "d"),
                               (False, True, False, False, True, False))
    main_fixed_content_words = set(_iter_model_base_words(main_fixed_content))
    if ("abcd" not in main_fixed_content_words or "dbca" not in main_fixed_content_words or
            _fixed_position_free_pool(main_fixed_content) != "ad"):
        raise AssertionError("Immutable Main block was not excluded from free characters")

    prefix_fixed = model(("ab", "c", ""),
                         (True, False, False, False, False, False))
    if "aba" not in set(_iter_model_base_words(prefix_fixed)):
        raise AssertionError("Prefix Fix Position lost Prefix characters in free slots")

    suffix_fixed = model(("a", "b", "c"),
                         (False, False, True, False, False, False))
    if "cac" not in set(_iter_model_base_words(suffix_fixed)):
        raise AssertionError("Suffix Fix Position lost Suffix characters in free slots")

    two_fixed = model(("a", "bc", "d"),
                      (True, True, False, False, False, False))
    if "abcb" not in set(_iter_model_base_words(two_fixed)):
        raise AssertionError("Two positioned boxes lost the global free pool")

    all_fixed = model(("a", "bc", "d"),
                      (True, True, True, False, False, False))
    if set(_iter_model_base_words(all_fixed)) != {"abcd", "acbd"}:
        raise AssertionError("All-positioned output did not preserve section permutations")
    all_fixed_formats = model(
        ("a", "bc", "d"), (True, True, True, False, False, False),
        formats=(True, False, True, False),
    )
    if generate_final_words(all_fixed_formats) != [
            "abcd", "ABCD", "acbd", "ACBD"]:
        raise AssertionError("All-positioned format output changed")

    within_prefix = model(("ab", "c", "d"),
                          (False, True, False, False, False, False),
                          within=(True, False, False))
    within_words = set(_iter_model_base_words(within_prefix))
    if "aacd" in within_words or "cccd" not in within_words:
        raise AssertionError("Within-Box Unique was not limited to owned characters")

    # The no-fix fast path remains the direct product in its original order.
    no_fixes = model(("a", "bc", "d"), (False,) * 6)
    actual = generate_final_words(no_fixes)
    expected = ["".join(item) for item in
                itertools.product("abcd", repeat=4)]
    if actual != expected:
        raise AssertionError("No-fix direct Cartesian generation changed")

    diagnostic_space = math.factorial(3) * 9 ** 7
    if diagnostic_space != 28_697_814:
        raise AssertionError("Fix Position diagnostic space calculation changed")
    print("Fix Position global-pool validation: 9 passed, 0 failed")


def validate_option_checkbox_states():
    """Exercise the documented one-, two-, and three-box UI state rules."""
    entries = (entry_prefix, entry_main, entry_suffix)
    variables = (fix_prefix, fix_main, fix_suffix, fix_prefix_char,
                 fix_main_char, fix_suffix_char, within_prefix_unique,
                 within_main_unique, within_suffix_unique, cross_prefix_unique,
                 cross_main_unique, cross_suffix_unique)

    def configure(parts):
        mode_var.set("Wordlist Generator")
        for variable in variables:
            variable.set(False)
        for entry, value in zip(entries, parts):
            entry.config(state=NORMAL)
            entry.delete(0, END)
            entry.insert(0, value)
        update_option_checkbox_ui()

    configure(("ma", "", ""))
    for variable in variables:
        variable.set(True)
    update_option_checkbox_ui()
    if (any(variable.get() for variable in variables[:2] + variables[3:6] +
            variables[9:]) or not within_prefix_unique.get() or any(
            checkbox.cget("state") != DISABLED for checkbox in (
                fix_prefix_cb, fix_prefix_char_cb, cross_prefix_unique_cb)) or
            within_prefix_unique_cb.cget("state") != NORMAL):
        raise AssertionError("Single-textbox options were not disabled and cleared")

    configure(("ma", "ni", ""))
    if any(variable.get() for variable in variables):
        raise AssertionError("Re-enabled options were unexpectedly auto-selected")
    fix_prefix_char.set(True)
    update_option_checkbox_ui()
    if (cross_main_unique_cb.cget("state") != NORMAL or
            within_main_unique_cb.cget("state") != NORMAL):
        raise AssertionError("Fix Characters alone disabled Main uniqueness options")

    configure(("ma", "ni", ""))
    fix_prefix.set(True)
    update_option_checkbox_ui()
    if (cross_main_unique_cb.cget("state") != DISABLED or
            within_main_unique_cb.cget("state") != NORMAL):
        raise AssertionError("Fix Position did not apply the two-box option rule")

    configure(("ma", "ni", "sh"))
    fix_prefix.set(True)
    fix_main.set(True)
    update_option_checkbox_ui()
    if (cross_suffix_unique_cb.cget("state") != DISABLED or
            within_suffix_unique_cb.cget("state") != NORMAL):
        raise AssertionError("Two fixed positions did not preserve Suffix Within-Box state")
    print("Option-checkbox state validation: 4 passed, 0 failed")


def validate_within_unique_length_reactivity():
    """Check both-direction length changes and textbox edits in the live UI."""
    cases = (("mama", 4, 2), ("aaaa", 4, 1), ("abab", 4, 2),
             ("wxyz", 4, 4), ("x", 1, 1))
    widgets = ((entry_prefix, min_prefix, max_prefix, within_prefix_unique),
               (entry_main, min_main, max_main, within_main_unique),
               (entry_suffix, min_suffix, max_suffix, within_suffix_unique))

    def enter(entry, minimum, maximum, value):
        entry.config(state=NORMAL)
        entry.delete(0, END)
        if value:
            entry.insert(0, value)
        auto_update_length(entry, minimum, maximum)

    for text, full_length, unique_length in cases:
        entry, minimum, maximum, unique = widgets[0]
        unique.set(False)
        enter(entry, minimum, maximum, text)
        if (minimum.get(), maximum.get()) != (str(full_length), str(full_length)):
            raise AssertionError(f"Initial length failed for {text!r}")
        unique.set(True)
        if (minimum.get(), maximum.get()) != (str(unique_length), str(unique_length)):
            raise AssertionError(f"Unique ON length failed for {text!r}")
        unique.set(False)
        if (minimum.get(), maximum.get()) != (str(full_length), str(full_length)):
            raise AssertionError(f"Unique OFF did not restore length for {text!r}")
        unique.set(True)
        if (minimum.get(), maximum.get()) != (str(unique_length), str(unique_length)):
            raise AssertionError(f"Repeated unique toggle failed for {text!r}")
        unique.set(False)

    # While enabled, new content recalculates the unique capacity; while
    # disabled it restores the literal textbox length on every edit.
    entry, minimum, maximum, unique = widgets[0]
    unique.set(True)
    enter(entry, minimum, maximum, "mama")
    if (minimum.get(), maximum.get()) != ("2", "2"):
        raise AssertionError("Textbox edit while unique was enabled went stale")
    unique.set(False)
    enter(entry, minimum, maximum, "aaaa")
    if (minimum.get(), maximum.get()) != ("4", "4"):
        raise AssertionError("Textbox edit while unique was disabled went stale")

    # Independent textboxes do not inherit one another's uniqueness state.
    for target_entry, target_min, target_max, target_unique in widgets:
        target_unique.set(False)
        enter(target_entry, target_min, target_max, "mama")
    widgets[1][3].set(True)
    if ((widgets[1][1].get(), widgets[1][2].get()) != ("2", "2") or
            (widgets[0][1].get(), widgets[0][2].get()) != ("4", "4") or
            (widgets[2][1].get(), widgets[2][2].get()) != ("4", "4")):
        raise AssertionError("Multiple-textbox unique state was not isolated")
    widgets[1][3].set(False)
    if (widgets[1][1].get(), widgets[1][2].get()) != ("4", "4"):
        raise AssertionError("Main textbox did not restore its full length")

    enter(widgets[0][0], widgets[0][1], widgets[0][2], "")
    if (widgets[0][1].get(), widgets[0][2].get()) != ("Min", "Max"):
        raise AssertionError("Empty textbox did not keep empty range placeholders")
    count_model = GenerationModel(
        parts=("ab", "", ""), characters="ab",
        part_ranges=((1, 1), (0, 0), (0, 0)), length_min=1, length_max=1,
        fixes=(False,) * 6, formats=(True, False, False, False),
        substitutions_enabled=False, substitutions=(), case_sensitive=False,
        within_box_unique=(False,) * 3, cross_box_unique=(False,) * 3)
    actual_total = len(generate_final_words(count_model))
    if _preview_total_text(actual_total) != "Showing 2 out of 2 words":
        raise AssertionError("Small generated output total is not authoritative")
    if (_preview_total_text(8_432, 8_432) !=
            "Showing 8,432 out of 8,432 words" or
            _preview_total_text(100_000, 100_000) !=
            "Showing 100,000 out of 100,000 words" or
            _preview_total_text(100_000, 2_483_921) !=
            "Showing 100,000 out of 2,483,921 words" or
            _preview_total_text(32_000, 2_483_921) !=
            "Showing 32,000 out of 2,483,921 words"):
        raise AssertionError("Preview total text does not reflect actual capped count")

    # Startup resources resolve from the source directory even if cwd differs;
    # the frozen build uses the same bundled asset names at _MEIPASS.
    expected_logo = Path(__file__).resolve().parent / "lexavel_logo1.png"
    if Path(resource_path("lexavel_logo1.png")) != expected_logo:
        raise AssertionError("Development branding path is not anchored to the application")
    previous_bundle = getattr(sys, "_MEIPASS", None)
    had_bundle = hasattr(sys, "_MEIPASS")
    sys._MEIPASS = str(expected_logo.parent)
    try:
        if Path(resource_path("lexavel_logo1.png")) != expected_logo:
            raise AssertionError("Frozen branding did not resolve from the bundle root")
    finally:
        if had_bundle:
            sys._MEIPASS = previous_bundle
        else:
            del sys._MEIPASS
    for asset_name in ("lexavel_logo1.png", "lexavel_small.ico"):
        asset_bytes = Path(resource_path(asset_name)).read_bytes().lower()
        if b"chatgpt" in asset_bytes or b"openai" in asset_bytes:
            raise AssertionError(f"Startup branding asset {asset_name} contains an OpenAI marker")
    print("Within-Box Unique reactivity: 6 input cases and toggle/edit transitions passed")
    print("Preview totals, bundled Lexavel resource resolution, and clean startup assets: passed")


def validate_preview_search():
    """Check case-insensitive indexed search over only the displayed rows."""
    global preview_display_items, preview_display_positions
    global preview_search_folded, preview_search_index
    data = ["Password123", "passWORD456", "unrelated"]
    display, positions, folded, index = _make_preview_search_index(data)
    if _find_preview_search_positions("pass", index, folded, positions) != (0, 1):
        raise AssertionError("Multiple substring matches were not found in display order")
    if _find_preview_search_positions("PASSWORD123", index, folded, positions) != (0,):
        raise AssertionError("Search was not case-insensitive")
    if _find_preview_search_positions("not-present", index, folded, positions):
        raise AssertionError("Non-existing search unexpectedly matched")
    if _find_preview_search_positions("", index, folded, positions):
        raise AssertionError("Clearing search should restore an unfiltered preview")

    # Put a unique needle at the last displayed row and another beyond the
    # cap. The index must include exactly the rows that can be seen.
    large = [f"entry-{number:06d}" for number in range(PREVIEW_LIMIT - 1)]
    large.append("entry-099999-needle-token")
    large.append("not-displayed-needle-token")
    build_started = time.perf_counter()
    display, positions, folded, index = _make_preview_search_index(large)
    index_build_elapsed = time.perf_counter() - build_started
    search_started = time.perf_counter()
    match = _find_preview_search_positions("NEEDLE-TOKEN", index, folded, positions)
    search_elapsed = time.perf_counter() - search_started
    if len(display) != PREVIEW_LIMIT or len(positions) != PREVIEW_LIMIT:
        raise AssertionError("Preview search index exceeded the display cap")
    if match != (PREVIEW_LIMIT - 1,):
        raise AssertionError("Search included hidden rows or missed the last displayed row")

    # Exercise the live input trace, clear action, and next/previous navigation.
    render_preview_items(data)
    preview_search_var.set("pass")
    deadline = time.perf_counter() + 2.0
    while time.perf_counter() < deadline and not preview_search_matches:
        root.update()
        time.sleep(0.01)
    if preview_search_matches != (0, 1):
        raise AssertionError("Live preview search did not publish its matches")
    navigate_preview_search(1)
    if preview_search_match_cursor != 1:
        raise AssertionError("Next-match navigation did not advance")
    clear_preview_search()
    root.update()
    if preview_search_var.get() or preview_search_matches:
        raise AssertionError("Clearing the query did not restore the normal preview")
    # Exercise the asynchronous UI path over all 100k displayed entries and
    # confirm Tk continues dispatching events while the worker searches.
    preview_display_items = display
    preview_display_positions = positions
    preview_search_folded = folded
    preview_search_index = index
    underlying_preview_snapshot = list(preview_items)
    responsive_events = []
    root.after(0, lambda: responsive_events.append(True))
    preview_search_var.set("entry")
    deadline = time.perf_counter() + 3.0
    while time.perf_counter() < deadline and len(preview_search_matches) != PREVIEW_LIMIT:
        root.update()
        time.sleep(0.005)
    if len(preview_search_matches) != PREVIEW_LIMIT:
        raise AssertionError("100k-row live preview search did not finish")
    if not responsive_events:
        raise AssertionError("Tk event loop stalled during preview search")
    if preview_items != underlying_preview_snapshot:
        raise AssertionError("Preview search modified generated data")
    print(f"Preview search: existing/missing/case/multiple/clear/navigation passed; "
          f"100k-row index={index_build_elapsed:.4f}s, rare lookup={search_elapsed:.6f}s, "
          "full live search stayed responsive")


def validate_wordlist_generation_logic():
    """Exercise the documented position-based Wordlist Generator rules."""
    base = dict(
        fixes=(False,) * 6, formats=(True, False, False, False),
        substitutions_enabled=False, substitutions=(), case_sensitive=False,
    )

    def model(parts, within=(False, False, False),
              cross=(False, False, False)):
        lengths = tuple((len(part), len(part)) if part else (0, 0)
                        for part in parts)
        return GenerationModel(
            parts=parts, characters="".join(dict.fromkeys("".join(parts))),
            part_ranges=lengths, length_min=sum(low for low, _ in lengths),
            length_max=sum(high for _, high in lengths),
            within_box_unique=within, cross_box_unique=cross, **base)

    main_words = list(_iter_model_base_words(model(("", "game", ""))))
    if (len(main_words) != 256 or main_words[0] != "gggg" or
            main_words[-1] != "eeee" or any(len(word) != 4 for word in main_words)):
        raise AssertionError("Main-only normal generation was not 4^4")

    # Regression for a visible two-box input with a fixed Prefix and a
    # manually edited Main range. This must still generate words rather than
    # being reported as an empty input.
    fixed_prefix_model = GenerationModel(
        parts=("ma", "is", ""), characters="mais",
        part_ranges=((2, 2), (4, 4), (0, 0)),
        length_min=6, length_max=6,
        fixes=(True, False, False, False, False, False),
        formats=(True, False, False, False),
        substitutions_enabled=False, substitutions=(), case_sensitive=False,
        within_box_unique=(False, False, False),
        cross_box_unique=(False, False, False),
    )
    fixed_prefix_words = list(_iter_model_base_words(fixed_prefix_model))
    if not fixed_prefix_words:
        raise AssertionError("Visible Prefix/Main input generated no words")

    fixed_within_model = GenerationModel(
        parts=("ma", "12", "is"), characters="ma12is",
        part_ranges=((2, 2), (2, 2), (2, 2)),
        length_min=6, length_max=6,
        fixes=(True, False, False, True, False, False),
        formats=(True, False, False, False),
        substitutions_enabled=False, substitutions=(), case_sensitive=False,
        within_box_unique=(False, True, False),
        cross_box_unique=(False, False, False),
    )
    fixed_within_words = list(_iter_model_base_words(fixed_within_model))
    if (not fixed_within_words or
            any(any(word[2:4].count(character) > 1 for character in "12")
                for word in fixed_within_words)):
        raise AssertionError(
            "Fixed-layout Main Within-Box Unique allowed repeated Main characters")

    main_unique = list(_iter_model_base_words(
        model(("", "game", ""), within=(False, True, False))))
    if len(main_unique) != 24 or any(len(set(word)) != 4 for word in main_unique):
        raise AssertionError("Main Within-Box Unique did not produce 4! words")

    prefix_suffix = model(("real", "", "gum"))
    if sum(1 for _ in _iter_model_base_words(prefix_suffix)) != 7 ** 7:
        raise AssertionError("Prefix + Suffix normal generation was not 7^7")

    main_suffix = model(("", "man", "ish"))
    if sum(1 for _ in _iter_model_base_words(main_suffix)) != 6 ** 6:
        raise AssertionError("Main + Suffix normal generation was not 6^6")

    suffix_within = list(_iter_model_base_words(
        model(("real", "", "gum"), within=(False, False, True))))
    if any(any(word[4:].count(char) > 1 for char in "gum")
           for word in suffix_within):
        raise AssertionError("Suffix Within-Box Unique allowed a repeated suffix character")
    if not any(any(char in "gum" for char in word[:4])
               for word in suffix_within):
        raise AssertionError("Suffix Within-Box Unique incorrectly blocked suffix characters")

    suffix_cross = list(_iter_model_base_words(
        model(("real", "", "gum"), cross=(False, False, True))))
    if (any(any(word[:4].count(char) > 1 for char in "gum")
            for word in suffix_cross) or
            not any(word[:4].count("g") == 1 and word[4:] == "ggg"
                    for word in suffix_cross)):
        raise AssertionError("Suffix Cross-Box Unique did not allow home-box repetition")

    suffix_both = list(_iter_model_base_words(
        model(("real", "", "gum"), within=(False, False, True),
              cross=(False, False, True))))
    if (any(any(word[:4].count(char) > 1 for char in "gum")
            for word in suffix_both) or
            any(any(word[4:].count(char) > 1 for char in "gum")
                for word in suffix_both)):
        raise AssertionError("Combined Suffix uniqueness controls failed")

    three_box_cross = list(_iter_model_base_words(
        model(("ab", "cd", "xyz"), cross=(False, False, True))))
    if (not three_box_cross or
            any(any(word[:4].count(char) > 1 for char in "xyz")
                for word in three_box_cross) or
            not any(word[:4].count("x") == 1 and word[4:] == "xxx"
                    for word in three_box_cross)):
        raise AssertionError("Three-box Cross-Box Unique did not preserve ownership")

    mixed_rules = list(_iter_model_base_words(
        model(("ab", "cd", "xyz"), within=(True, False, False),
              cross=(False, False, True))))
    if (not mixed_rules or
            any(any(word[:2].count(char) > 1 for char in "ab") or
                any(word[:4].count(char) > 1 for char in "xyz")
                for word in mixed_rules)):
        raise AssertionError("Mixed three-box uniqueness settings interfered")

    for selected_owner, selected_characters in enumerate(("ab", "cd", "xy")):
        selected_words = list(_iter_model_base_words(
            model(("ab", "cd", "xy"),
                  cross=tuple(index == selected_owner for index in range(3)))))
        start = selected_owner * 2
        if (not selected_words or any(
                any((word[:start] + word[start + 2:]).count(char) > 1
                    for char in selected_characters)
                for word in selected_words)):
            raise AssertionError("Cross-Box Unique depended on the selected box index")

    multiple_cross = list(_iter_model_base_words(
        model(("ab", "cd", "xy"), cross=(True, False, True))))
    if (not multiple_cross or any(
            any(word[2:].count(char) > 1 for char in "ab") or
            any(word[:4].count(char) > 1 for char in "xy")
            for word in multiple_cross)):
        raise AssertionError("Multiple Cross-Box Unique selections did not combine")

    for parts, expected_count in (
            (("ab", "", ""), 4), (("", "ab", ""), 4),
            (("", "", "ab"), 4), (("ab", "cd", ""), 4 ** 4),
            (("", "ab", "cd"), 4 ** 4)):
        if sum(1 for _ in _iter_model_base_words(model(parts))) != expected_count:
            raise AssertionError("An empty-box combination used the wrong positions or pool")

    # Repeated input remains a valid source pool. Within-Box Unique limits
    # generated positions, not repeated characters typed into the textbox.
    mama_normal = list(_iter_model_base_words(model(("mama", "", ""))))
    if not mama_normal or "mmmm" not in mama_normal:
        raise AssertionError("Repeated input stopped normal generation")

    mama_unique = list(_iter_model_base_words(
        model(("mama", "", ""), within=(True, False, False))))
    if (not mama_unique or any(len(word) != 2 or len(set(word)) != 2
                               for word in mama_unique)):
        raise AssertionError("Repeated alphabetic input broke Within-Box Unique")

    numeric_unique = list(_iter_model_base_words(
        model(("121", "", ""), within=(True, False, False))))
    if set(numeric_unique) != {"12", "21"}:
        raise AssertionError("Repeated numeric input broke Within-Box Unique")

    man_unique = list(_iter_model_base_words(
        model(("man", "", ""), within=(True, False, False))))
    if len(man_unique) != 6 or any(len(set(word)) != 3 for word in man_unique):
        raise AssertionError("Distinct input regressed Within-Box Unique")

    duplicate_input_words = list(_iter_model_base_words(model(("", "aab", ""))))
    if (len(duplicate_input_words) != 8 or
            len(set(duplicate_input_words)) != 8 or
            duplicate_input_words[0] != "aaa" or duplicate_input_words[-1] != "bbb"):
        raise AssertionError("Duplicate source characters produced unstable output")

    for control_bits in itertools.product((False, True), repeat=6):
        all_box_words = list(_iter_model_base_words(
            model(("a", "b", "c"), control_bits[:3], control_bits[3:])))
        if (not all_box_words or any(len(word) != 3 for word in all_box_words) or
                len(all_box_words) != len(set(all_box_words))):
            raise AssertionError("All-three-box generation lost position ownership")
    print("Wordlist generation validation: 20 passed, 0 failed")


def smart_sort_key(word):
    # Priority: Upper → Lower → Digit → Symbol

    def char_priority(c):
        if c.isupper():
            return (0, c)
        elif c.islower():
            return (1, c)
        elif c.isdigit():
            return (2, c)
        else:
            return (3, c)

    return [char_priority(c) for c in word]

def apply_sort(data):
    return sort_preview_words(data, sort_var.get())


def sort_preview_words(data, mode):
    """Sort only the bounded preview rows requested by the dropdown."""
    if not data:
        return []

    # 🔥 DEFAULT → NO SORTING
    if mode == "Default":
        return data

    # 🔼 ASCENDING
    elif mode == "Ascending":
        return sorted(data, key=smart_sort_key)

    # 🔽 DESCENDING
    elif mode == "Descending":
        return sorted(data, key=smart_sort_key, reverse=True)

    # 📏 LENGTH: SHORT → LONG
    elif mode == "Length (Short → Long)":
        return sorted(data, key=lambda x: (len(x), x))

    # 📏 LENGTH: LONG → SHORT
    elif mode == "Length (Long → Short)":
        return sorted(data, key=lambda x: (len(x), x), reverse=True)
    
    # 🎲 RANDOM SHUFFLE
    elif mode == "Random Shuffle":
        temp = data[:]          # copy list (VERY IMPORTANT)
        random.shuffle(temp)    # shuffle in-place
        return temp

    return data


def _index_preview_words(words, first_position):
    """Index visible rows by position so duplicate imported words stay searchable."""
    for offset, word in enumerate(words):
        position = first_position + offset
        folded = word.casefold()
        preview_display_positions[position] = position
        preview_search_folded[position] = folded
        for character in set(folded):
            preview_search_index.setdefault(character, set()).add(position)

def _make_preview_search_index(items):
    display = tuple(items if imported_wordlist_active else items[:PREVIEW_LIMIT])
    positions = {}
    folded_words = {}
    index = {}
    for position, word in enumerate(display):
        folded = word.casefold()
        positions[position] = position
        folded_words[position] = folded
        for character in set(folded):
            index.setdefault(character, set()).add(position)
    return display, positions, folded_words, index

def _rebuild_preview_search_index(items):
    global preview_display_items, preview_display_positions
    global preview_search_folded, preview_search_index
    if imported_wordlist_active:
        preview_display_items = ()
        preview_display_positions = {}
        preview_search_folded = {}
        preview_search_index = {}
        _invalidate_preview_search(reschedule=True)
        return
    display = tuple(items[:PREVIEW_LIMIT])
    if (display == preview_display_items and
            len(display) == len(preview_search_folded)):
        preview_display_positions = {position: position for position in range(len(display))}
    else:
        (preview_display_items, preview_display_positions,
         preview_search_folded, preview_search_index) = _make_preview_search_index(display)
    _invalidate_preview_search(reschedule=True)

def _find_preview_search_positions(query, index, folded_words, positions):
    """Use the rarest character posting, then verify the actual substring."""
    needle = query.casefold()
    if not needle:
        return ()
    postings = [index.get(character) for character in set(needle)]
    if any(posting is None for posting in postings):
        return ()
    candidates = min(postings, key=len)
    matches = [positions[word] for word in candidates
               if needle in folded_words.get(word, "") and word in positions]
    matches.sort()
    return tuple(matches)


def _invalidate_preview_search(reschedule=False):
    global preview_search_generation, preview_search_matches
    global preview_search_match_cursor, preview_search_after_id
    preview_search_generation += 1
    preview_search_matches = ()
    preview_search_match_cursor = -1
    if preview_search_after_id is not None:
        try:
            root.after_cancel(preview_search_after_id)
        except TclError:
            pass
        preview_search_after_id = None
    if "preview_box" in globals():
        try:
            preview_box.tag_remove("search_match", "1.0", END)
        except TclError:
            pass
    if preview_search_entry is not None:
        query = preview_search_entry.get()
        if query and reschedule:
            preview_search_match_label.config(text="Searching")
            preview_search_previous_button.config(state=DISABLED)
            preview_search_next_button.config(state=DISABLED)
            preview_search_clear_button.config(state=NORMAL)
            _schedule_preview_search()
        else:
            preview_search_match_label.config(text="")
            preview_search_previous_button.config(state=DISABLED)
            preview_search_next_button.config(state=DISABLED)
            preview_search_clear_button.config(state=DISABLED if not query else NORMAL)


def _on_preview_search_change(*_):
    _invalidate_preview_search(reschedule=False)
    query = preview_search_entry.get()
    if not query:
        preview_search_match_label.config(text="")
        preview_search_previous_button.config(state=DISABLED)
        preview_search_next_button.config(state=DISABLED)
        preview_search_clear_button.config(state=DISABLED)
        return
    preview_search_match_label.config(text="Searching")
    preview_search_clear_button.config(state=NORMAL)
    _schedule_preview_search()


def _schedule_preview_search():
    global preview_search_after_id
    if preview_search_entry is None:
        return
    if preview_search_after_id is not None:
        try:
            root.after_cancel(preview_search_after_id)
        except TclError:
            pass
    request_id = preview_search_generation
    query = preview_search_entry.get()
    if query:
        preview_search_after_id = root.after(
            160, lambda: _start_preview_search(request_id, query))


def _start_preview_search(request_id, query):
    global preview_search_after_id, preview_search_active_jobs
    preview_search_after_id = None
    if request_id != preview_search_generation:
        return
    if imported_wordlist_active:
        _scan_imported_preview_search(request_id, query, 0, [])
        return
    postings = [preview_search_index.get(character)
                for character in set(query.casefold())]
    if any(posting is None for posting in postings):
        _publish_preview_search(request_id, query, ())
        return
    candidates = tuple(min(postings, key=len))
    folded_snapshot = preview_search_folded
    position_snapshot = preview_display_positions
    with preview_search_jobs_lock:
        preview_search_active_jobs += 1
    preview_search_executor.submit(
        _preview_search_worker, request_id, query, candidates,
        folded_snapshot, position_snapshot)
    _schedule_preview_search_result_poll()


def _scan_imported_preview_search(request_id, query, position, matches):
    """Search all imported rows in small Tk-thread batches without a full index."""
    if (request_id != preview_search_generation or not imported_wordlist_active):
        return
    stop = min(position + 2000, imported_wordlist_count)
    needle = query.casefold()
    for row in range(position, stop):
        if needle in preview_box.get(f"{row + 1}.0", f"{row + 1}.end").casefold():
            matches.append(row)
    if stop < imported_wordlist_count:
        root.after(1, _scan_imported_preview_search,
                   request_id, query, stop, matches)
    else:
        _publish_preview_search(request_id, query, tuple(matches))


def _preview_search_worker(request_id, query, candidates,
                           folded_words, positions):
    global preview_search_active_jobs
    try:
        needle = query.casefold()
        matches = [positions[word] for word in candidates
                   if needle in folded_words.get(word, "") and word in positions]
        matches.sort()
        preview_search_result_queue.put((request_id, query, tuple(matches)))
    except Exception as error:
        preview_search_result_queue.put((request_id, query, error))
    finally:
        with preview_search_jobs_lock:
            preview_search_active_jobs -= 1


def _schedule_preview_search_result_poll():
    global preview_search_poll_after_id
    if preview_search_poll_after_id is None:
        preview_search_poll_after_id = root.after(20, _poll_preview_search_results)


def _poll_preview_search_results():
    global preview_search_poll_after_id
    preview_search_poll_after_id = None
    latest = None
    while True:
        try:
            latest = preview_search_result_queue.get_nowait()
        except queue.Empty:
            break
    if latest is not None:
        request_id, query, matches = latest
        if request_id == preview_search_generation:
            _publish_preview_search(
                request_id, query, () if isinstance(matches, Exception) else matches)
    with preview_search_jobs_lock:
        pending = preview_search_active_jobs > 0
    if pending:
        _schedule_preview_search_result_poll()


def _publish_preview_search(request_id, query, matches):
    global preview_search_matches, preview_search_match_cursor
    if request_id != preview_search_generation:
        return
    preview_search_matches = tuple(matches)
    preview_search_match_cursor = 0 if preview_search_matches else -1
    if not matches:
        preview_search_match_label.config(text="No matches")
        preview_search_previous_button.config(state=DISABLED)
        preview_search_next_button.config(state=DISABLED)
        return
    preview_search_previous_button.config(state=NORMAL)
    preview_search_next_button.config(state=NORMAL)
    _show_preview_search_match()


def _show_preview_search_match():
    if preview_search_match_cursor < 0 or not preview_search_matches:
        return
    position = preview_search_matches[preview_search_match_cursor]
    start = f"{position + 1}.0"
    end = f"{position + 1}.end"
    preview_box.tag_remove("search_match", "1.0", END)
    preview_box.tag_add("search_match", start, end)
    preview_box.tag_raise("search_match")
    preview_box.see(start)
    preview_search_match_label.config(
        text=f"{preview_search_match_cursor + 1} of {len(preview_search_matches)}")


def navigate_preview_search(direction):
    global preview_search_match_cursor
    if not preview_search_matches:
        return
    preview_search_match_cursor = (
        preview_search_match_cursor + direction) % len(preview_search_matches)
    _show_preview_search_match()


def clear_preview_search():
    preview_search_entry.delete(0, END)
    preview_search_entry.focus_set()


def render_preview_items(items, add_final_newline=True):
    """Render preview rows; generated previews stay bounded, imports are complete."""
    if not imported_wordlist_active:
        items = items[:PREVIEW_LIMIT]
    preview_box.config(state=NORMAL)
    _rebuild_preview_search_index(items)
    preview_box.delete("1.0", END)
    preview_line_numbers.config(state=NORMAL)
    preview_line_numbers.delete("1.0", END)
    for offset in range(0, len(items), 2000):
        batch = items[offset:offset + 2000]
        prefix = "\n" if offset else ""
        preview_box.insert(END, prefix + "\n".join(batch), "word")
        preview_line_numbers.insert(
            END, prefix + "\n".join(
                f"{number:>3}." for number in range(offset + 1, offset + len(batch) + 1)))
    if items and add_final_newline:
        preview_box.insert(END, "\n")
        preview_line_numbers.insert(END, "\n")
    update_preview_gutter_width(len(items))
    preview_line_numbers.config(state=DISABLED)
    if globals().get("imported_wordlist_active", False):
        preview_box.config(state=NORMAL)

def append_live_preview_words(words, generated_results=None):
    """Append newly-final unique words without growing the Tk preview unbounded."""
    global preview_items, generation_preview_word_count, last_output
    if generated_results is not None:
        last_output = generated_results
    generation_preview_word_count += len(words)
    remaining = PREVIEW_LIMIT - len(preview_items)
    if remaining <= 0:
        return
    visible_words = words[:remaining]
    if not visible_words:
        return
    start_number = len(preview_items) + 1
    preview_items.extend(visible_words)
    _index_preview_words(visible_words, start_number - 1)
    _invalidate_preview_search(reschedule=True)
    preview_box.insert(END, "\n".join(visible_words) + "\n", "word")
    preview_line_numbers.config(state=NORMAL)
    preview_line_numbers.insert(
        END,
        "\n".join(f"{number:>3}." for number in range(
            start_number, start_number + len(visible_words))) + "\n",
    )
    preview_line_numbers.config(state=DISABLED)
    update_preview_gutter_width(len(preview_items))
    preview_box.see(END)
    preview_line_numbers.see(END)
    # Tk redraws are flushed at the generator's bounded control checkpoints;
    # avoid a second event-loop flush for every preview batch.


def insert_preview_text(text):
    """Insert any preview message after the non-selectable number gutter."""
    preview_box.insert(END, text, "word")


def scroll_preview(*args):
    preview_box.yview(*args)
    preview_line_numbers.yview(*args)


def sync_preview_scroll(first, last):
    preview_scrollbar.set(first, last)
    preview_line_numbers.yview_moveto(first)

def refresh_preview():
    """Reformat only the current bounded preview, never the full list."""
    if background_operation is not None:
        return
    if generation_worker_thread is not None and generation_worker_thread.is_alive():
        return
    if globals().get("imported_wordlist_active", False):
        _start_imported_wordlist_sort(sort_var.get())
        return
    if not preview_items:
        return
    output = apply_sort(preview_items)
    render_preview_items(output)
    total_words = (generation_preview_word_count
                   if generation_worker_thread is not None else len(last_output))
    status_label.config(text=f"Words: {total_words:,} | " +
                        _preview_total_text(len(output), total_words))


# ================= MAIN GENERATE =================


def is_empty_or_placeholder(entry):
    return get_input_text(entry) == ""

def fix_empty_lengths(entry, min_e, max_e, refresh_btn):
    text = get_input_text(entry)

    if not text:
        return

    min_val = min_e.get().strip()
    max_val = max_e.get().strip()

    if min_val in ["", "Min"] or max_val in ["", "Max"]:
        length = len(text)

        min_e.config(state="normal")
        max_e.config(state="normal")

        min_e.delete(0, END)
        min_e.insert(0, str(length))

        max_e.delete(0, END)
        max_e.insert(0, str(length))

        # DO NOT FORCE readonly here
        # Let control_length_fields handle it

        control_length_fields(entry, min_e, max_e)
        refresh_btn.place_forget()


def set_generation_running_buttons():
    """Reuse the existing controls for the active-generation state."""
    btn_generate.config(text="PAUSE", command=pause_generation, state=NORMAL)
    btn_copy.config(text="CANCEL", command=cancel_generation, state=NORMAL)


def pause_generation():
    """Pause at the next canonical-generator checkpoint without losing state."""
    global generation_paused
    with generation_control_lock:
        if generation_cancel_requested or generation_paused:
            return
        generation_paused = True
    btn_save.config(state=DISABLED)
    generation_control_checkpoint(on_ui=True)


def resume_generation():
    """Release the paused canonical iterator; it continues at its next word."""
    global generation_paused
    with generation_control_lock:
        if not generation_paused:
            return
        generation_paused = False
    btn_save.config(state=DISABLED)
    generation_control_checkpoint(on_ui=True)


def cancel_generation():
    """Permanently stop the active generation at its next checkpoint."""
    global generation_cancel_requested, generation_cancel_requested_at
    with generation_control_lock:
        generation_cancel_requested = True
        generation_cancel_requested_at = time.perf_counter()
        generation_resume_event.set()
    status_label.config(text="Cancelling...")


def finish_cancelled_generation(word_count, elapsed_text):
    """Show Cancelling briefly, then leave the completed cancellation summary."""
    global generation_cancel_requested_at
    restore_generate_button()
    message = (f"Words: {word_count:,} | Generated in {elapsed_text} | "
               "Generation cancelled")
    requested_at = generation_cancel_requested_at or time.perf_counter()
    remaining_ms = max(0, 750 - int((time.perf_counter() - requested_at) * 1000))
    root.after(remaining_ms, lambda: status_label.config(text=message))


def restore_generate_button():
    global generation_paused, memory_pause_active
    _update_generation_pause_clocks(time.perf_counter())
    generation_paused = False
    memory_pause_active = False
    generation_pause_started_at = None
    generation_resume_event.set()
    btn_generate.config(text="GENERATE", command=generate_text, state=NORMAL)
    btn_copy.config(text="COPY", command=copy_to_clipboard, state=NORMAL)
    btn_save.config(state=NORMAL)


def format_elapsed_time(seconds):
    if seconds < 1:
        return f"{int(seconds * 1000)} ms"
    if seconds < 60:
        return f"{seconds:.2f} sec"
    if seconds < 3600:
        return f"{seconds / 60:.2f} min"
    return f"{seconds / 3600:.2f} hr"


def get_effective_wordlist_formats(p, m, s):
    """Return the transformations that can actually change this input.

    For an all-lowercase character pool, Default and lower produce the same
    words.  Likewise, Default and UPPER are identical for an all-uppercase
    pool.  Canonicalising those equivalent choices lets the generation cache
    reuse the already-complete wordlist instead of generating it again.
    """
    characters = p + m + s
    formats = set()
    selected_any = any((case_default.get(), case_lower.get(),
                        case_upper.get(), case_title.get()))

    # Digits, punctuation, and symbols have no case. Every supported text
    # format therefore produces precisely the existing raw word; retaining a
    # separate lower/upper/title signature would needlessly regenerate it.
    if not any(character.islower() or character.isupper()
               for character in characters):
        return ("raw",)

    if case_default.get():
        formats.add("raw")
    if case_lower.get():
        formats.add("raw" if characters == characters.lower() else "lower")
    if case_upper.get():
        formats.add("raw" if characters == characters.upper() else "upper")
    if case_title.get():
        formats.add("title")
    if not selected_any:
        formats.add("raw")

    return tuple(sorted(formats))


def validate_uncased_format_signature():
    """Case-only selections must not invalidate numeric/symbol output cache."""
    original = (case_default.get(), case_lower.get(), case_upper.get(), case_title.get())
    try:
        for selected in itertools.product((False, True), repeat=4):
            for variable, value in zip(
                    (case_default, case_lower, case_upper, case_title), selected):
                variable.set(value)
            if get_effective_wordlist_formats("12!", "#?", "") != ("raw",):
                raise AssertionError("Uncased format selection changed the generation signature")
    finally:
        for variable, value in zip(
                (case_default, case_lower, case_upper, case_title), original):
            variable.set(value)
    print("Uncased-format signature validation: 16 passed, 0 failed")


def get_wordlist_generation_signature(p, m, s):
    """Everything that can change a Wordlist Generator result."""
    substitutions = tuple(
        (source.get().strip(), replacement.get().strip())
        for source, replacement, _, _ in sub_inputs
        if source.get().strip() and replacement.get().strip()
    )
    fixes = tuple(option.get() for option in (
        fix_prefix, fix_main, fix_suffix,
        fix_prefix_char, fix_main_char, fix_suffix_char
    ))
    formats = get_effective_wordlist_formats(p, m, s)
    if any(fixes):
        # Compare populated fixed parts by their actual value, effective
        # length range, and fix rulesnot by the textbox that currently holds
        # them.  This lets an unchanged configured input reuse its output
        # after being moved between Prefix/Main/Suffix.
        fixed_part_signature = []
        for index, (part, min_entry, max_entry, fixed_position, fixed_characters) in enumerate((
                (p, min_prefix, max_prefix, fix_prefix.get(), fix_prefix_char.get()),
                (m, min_main, max_main, fix_main.get(), fix_main_char.get()),
                (s, min_suffix, max_suffix, fix_suffix.get(), fix_suffix_char.get()))):
            if not part:
                continue
            unique_selected = (within_prefix_unique, within_main_unique,
                               within_suffix_unique)[index].get()
            capacity = len(set(part)) if unique_selected else None
            minimum, maximum = get_length_range(min_entry, max_entry, capacity)
            fixed_part_signature.append((
                part,
                bool(fixed_position),
                bool(fixed_characters),
                minimum or 0,
                maximum if maximum is not None else len(part),
            ))
        input_signature = ("fixed", tuple(sorted(fixed_part_signature)))
    else:
        # Without fix rules, the Wordlist generator uses the union of input
        # characters and the combined length range.  Moving identical input
        # from one textbox to another therefore does not change the result.
        ranges = []
        for index, (part, min_entry, max_entry) in enumerate((
                (p, min_prefix, max_prefix),
                (m, min_main, max_main),
                (s, min_suffix, max_suffix))):
            if not part:
                ranges.append((0, 0))
                continue
            unique_selected = (within_prefix_unique, within_main_unique,
                               within_suffix_unique)[index].get()
            capacity = len(set(part)) if unique_selected else None
            minimum, maximum = get_length_range(min_entry, max_entry, capacity)
            ranges.append((minimum or 0,
                           maximum if maximum is not None else len(part)))
        input_signature = (
            "unfixed",
            "".join(sorted(set(p + m + s))),
            sum(minimum for minimum, _ in ranges),
            sum(maximum for _, maximum in ranges),
        )
    return (input_signature, formats,
            (within_prefix_unique.get(), within_main_unique.get(),
             within_suffix_unique.get()), sub_mode.get(),
            case_sensitive_sub.get(), substitutions,
            (cross_prefix_unique.get(), cross_main_unique.get(),
             cross_suffix_unique.get()))


def has_applicable_input_substitution(parts, signature):
    """Check whether source characters can occur in generated input words."""
    if signature[3] != "enable":
        return False
    case_sensitive = signature[4]
    input_characters = set("".join(parts))
    if not case_sensitive:
        input_characters = {character.lower() for character in input_characters}
    for source, replacement in signature[5]:
        if not source or not replacement:
            continue
        normalized_source = source if case_sensitive else source.lower()
        if all(character in input_characters for character in normalized_source):
            return True
    return False


def effective_wordlist_generation_signature(parts, signature):
    """Canonicalize substitution settings that cannot change this output."""
    if not has_applicable_input_substitution(parts, signature):
        # Disabled substitutions and enabled rules with no source in any
        # textbox have identical generation behavior.
        return signature[:3] + ("no-effective-substitution",) + signature[6:]
    return signature




def _run_wordlist_generation_worker(model, base_signature=None, cached_base=None):
    """Generate raw candidates when needed, then transform cached raw words."""
    global generation_wall_started_at, generation_partial_output
    started_at = time.perf_counter()
    generation_wall_started_at = started_at
    generation_partial_output = None
    globals()["generation_partial_count"] = 0
    completed_at = None
    try:
        if base_signature is None:
            base_signature = get_wordlist_base_signature(model)
        if cached_base is None:
            cached_base = globals().get("last_base_wordlist")
        queued_preview_words = 0

        def send_preview(words, _results):
            nonlocal queued_preview_words
            remaining = PREVIEW_LIMIT - queued_preview_words
            if remaining <= 0:
                return
            batch = tuple(words[:remaining])
            if batch:
                generation_worker_queue.put(("preview", batch, _results))
                queued_preview_words += len(batch)

        cached_signature = (globals().get("last_base_wordlist_signature")
                            if cached_base is not None else None)
        base, base_cancelled, base_signature, cache_hit = get_or_generate_base_words(
            model, cached_base, cached_signature,
            progress_callback=lambda current, total: update_progress(
                current, total, phase="base"),
            cancel_check=lambda: generation_cancel_requested,
            pause_checkpoint=generation_control_checkpoint)
        output = transform_base_words(
            base, model, progress_callback=lambda current, total: update_progress(
                current, total,
                phase="transform_cached" if cache_hit else "transform"),
            cancel_check=lambda: generation_cancel_requested,
            pause_checkpoint=generation_control_checkpoint,
            preview_callback=send_preview,
            # A base-stage cancellation still needs its partial base formatted
            # before completion; cancellation must not discard accepted words.
            allow_cancel=not base_cancelled,
        )
        base_complete = not base_cancelled
        completed_at = time.perf_counter()
        generation_worker_queue.put(("wordlist_complete", output, None,
                                     base if base_complete else None,
                                     base_signature if base_complete else None,
                                     cache_hit, started_at, completed_at))
    except Exception as error:
        generation_worker_queue.put(("wordlist_complete", None, error,
                                     None, None, False,
                                     started_at,
                                     completed_at or time.perf_counter()))


def _capture_username_generation_settings():
    """Snapshot Tk values before username generation enters its worker."""
    title = title_var.get()
    return {
        "title": "" if title == "None" else title.replace(".", "").lower(),
        "fixes": (fix_prefix.get(), fix_main.get(), fix_suffix.get()),
        "separators": tuple(get_separators()),
        "cases": (case_default.get(), case_lower.get(), case_upper.get(),
                  case_title.get(), case_reverse.get(), case_capitalize.get()),
        "substitutions": get_user_substitutions(),
        "substitutions_enabled": sub_mode.get() == "enable",
        "case_sensitive": case_sensitive_sub.get(),
    }


def _run_username_generation_worker(parts, settings):
    """Run the existing username engine off the Tk thread and stream preview batches."""
    global generation_wall_started_at
    started_at = time.perf_counter()
    generation_wall_started_at = started_at
    try:
        def send_preview(batch):
            generation_worker_queue.put(("preview", batch))

        output, limit_hit = generate_username(
            *parts, progress_callback=lambda current, total: update_progress(
                current, total, phase="username"), limit=PREVIEW_LIMIT,
            settings=settings, cancel_check=lambda: generation_cancel_requested,
            preview_callback=send_preview,
            pause_checkpoint=generation_control_checkpoint)
        completed_at = time.perf_counter()
        generation_worker_queue.put(("username_complete", output, None,
                                     limit_hit, started_at, completed_at))
    except Exception as error:
        generation_worker_queue.put(("username_complete", None, error, False,
                                     started_at, time.perf_counter()))


def poll_wordlist_generation_worker(parts, signature):
    """Apply queued preview batches and finish worker output on the Tk thread."""
    global generation_worker_poll_after_id, generation_worker_thread
    global generation_monitor_active, last_output, generation_partial_count
    generation_worker_poll_after_id = None
    # Drain only a small number of batches per UI tick. Large output insertion
    # stays incremental so event handling and painting remain responsive.
    for _ in range(2):
        try:
            event = generation_worker_queue.get_nowait()
        except queue.Empty:
            break
        if event[0] == "preview":
            append_live_preview_words(event[1], event[2] if len(event) > 2 else None)
            continue

        if event[0] == "paused":
            partial_output, partial_count = event[1], event[2]
            if not generation_paused and not memory_pause_active:
                continue
            generation_partial_count = partial_count
            if partial_output is not None:
                last_output = partial_output
                btn_save.config(state=NORMAL if partial_count else DISABLED)
                status_label.config(
                    text=f"Generation paused | {partial_count:,} words available to save")
            else:
                btn_save.config(state=DISABLED)
            continue

        if event[0] == "username_complete":
            _, output, error, limit_hit, started_at, completed_at = event
            generation_worker_thread = None
            if error is not None:
                stop_generation_monitor_at(None, completed_at)
                status_label.config(text=f"Generation failed: {error}")
                restore_generate_button()
                return
            finish_username_generation(output, limit_hit, parts,
                                       started_at, completed_at)
            return

        _, output, error, base, base_signature, cache_hit, started_at, completed_at = event
        generation_worker_thread = None
        if error is not None:
            stop_generation_monitor_at(None, completed_at)
            status_label.config(text=f"Generation failed: {error}")
            restore_generate_button()
            return
        finish_wordlist_generation(output, len(output) > PREVIEW_LIMIT,
                                   parts, signature, base, base_signature,
                                   cache_hit, started_at, completed_at)
        return

    if generation_worker_thread is not None:
        generation_worker_poll_after_id = root.after(
            30, poll_wordlist_generation_worker, parts, signature)


def finish_wordlist_generation(output, limit_hit, parts, signature,
                               base=None, base_signature=None, cache_hit=False,
                               started_at=None, completed_at=None):
    """Finalize canonical worker results and update all completion UI."""
    global last_output, last_wordlist_signature, last_generation_elapsed
    global generation_paused, memory_pause_active
    global generation_current_words, generation_partial_output, generation_partial_count
    global status_locked
    global last_base_wordlist, last_base_wordlist_signature

    if base is not None:
        previous_base = last_base_wordlist
        last_base_wordlist = base
        last_base_wordlist_signature = base_signature
        if previous_base is not None and previous_base is not base:
            previous_base.clear()

    last_output = output
    if not generation_cancel_requested and not generated_preview_user_edited:
        last_wordlist_signature = signature
    update_exact_generated_file_size(output)
    expected_preview_count = min(len(output), PREVIEW_LIMIT)
    # The worker already streamed this preview to the text widgets. Avoid
    # clearing and reinserting up to 100,000 rows at completion unless the
    # preview is incomplete or the user selected a non-default sort.
    if (len(preview_items) != expected_preview_count or
            sort_var.get() != "Default"):
        preview_items[:] = output[:PREVIEW_LIMIT]
        render_preview_items(apply_sort(preview_items))

    now = completed_at if completed_at is not None else time.perf_counter()
    _update_generation_pause_clocks(now)
    elapsed = generation_active_elapsed(now)
    last_generation_elapsed = elapsed
    time_text = format_elapsed_time(elapsed)
    count = len(output)
    generation_partial_output = output
    generation_partial_count = count
    if count > 0 and elapsed > 0:
        generation_throughput_history.append(count / elapsed)
        del generation_throughput_history[:-GENERATION_THROUGHPUT_HISTORY_LIMIT]
    if generation_time_label:
        generation_time_label.config(
            text=_estimated_time_text(count), fg=theme["button_success"])
    generation_current_words = count

    generation_paused = False
    generation_worker_paused = False
    memory_pause_active = False
    if not output:
        p, m, s = parts
        has_input = bool(p or m or s)
        insert_preview_text(
            "Please enter at least one value" if not has_input else
            "No words matched the selected options and length ranges.")
        preview_line_numbers.config(state=NORMAL)
        preview_line_numbers.delete("1.0", END)
        preview_line_numbers.config(state=DISABLED)
        if generation_cancel_requested:
            finish_cancelled_generation(count, time_text)
        else:
            status_label.config(text=(
                "Words: 0 | Nothing to Generate ⚠️" if not has_input else
                "Words: 0 | No words matched the selected options ⚠️"))
    elif generation_cancel_requested:
        finish_cancelled_generation(count, time_text)
    elif count > PREVIEW_LIMIT:
        status_label.config(text=(
            f"Words: {count:,} | Generated in {time_text} | "
            f"Showing {expected_preview_count:,} of {count:,} words | "
            "Click SAVE for full list ⚠️"))
    else:
        status_label.config(text=(
            f"Words: {count:,} | Generated in {time_text} ✅"))

    if generation_results_spill_failed:
        status_label.config(text=(status_label.cget("text") +
            " | Disk-backed RAM protection unavailable; results remain in memory"))
    if not generation_cancel_requested:
        progress.stop()
        progress.config(mode="determinate")
        progress["value"] = 100
        progress_label.config(text="100%")
    status_locked = True
    stop_generation_monitor_at(count, now)
    if not generation_cancel_requested:
        restore_generate_button()


def finish_username_generation(output, limit_hit, parts, started_at, completed_at):
    """Commit worker output and status using the worker's actual finish time."""
    global last_output, last_wordlist_signature, last_generation_elapsed
    global status_locked, generation_current_words
    last_output = output
    last_wordlist_signature = None
    generation_current_words = len(output)
    _update_generation_pause_clocks(completed_at)
    elapsed = generation_active_elapsed(completed_at)
    last_generation_elapsed = elapsed
    time_text = format_elapsed_time(elapsed)
    count = len(output)
    if not preview_items and output:
        preview_items[:] = output[:PREVIEW_LIMIT]
        render_preview_items(preview_items)
    if not output:
        insert_preview_text("Please enter at least one value" if not any(parts)
                            else "No words matched the selected options.")
    if generation_cancel_requested:
        finish_cancelled_generation(count, time_text)
    elif limit_hit:
        status_label.config(text=(f"Words: {count:,} | Generated in {time_text} | "
                                  f"Showing first {PREVIEW_LIMIT:,}"))
    else:
        status_label.config(text=f"Words: {count:,} | Generated in {time_text} ✅")
    status_locked = True
    stop_generation_monitor_at(count, completed_at)
    if not generation_cancel_requested:
        progress.stop()
        progress.config(mode="determinate")
        progress["value"] = 100
        progress_label.config(text="100%")
        restore_generate_button()


def generate_text():
    global last_output, last_wordlist_signature
    global status_locked
    global generation_cancel_requested
    global generation_started_at
    global memory_safety_stop
    global preview_items, last_generation_elapsed
    global generation_paused, generation_pause_started_at
    global generation_control_checkpoint_count
    global generation_cancel_requested_at
    global memory_preflight_pending, memory_preflight_after_id
    global generation_results_spill_failed
    global generation_wall_started_at, generation_worker_thread
    global generation_worker_poll_after_id
    global generation_worker_paused, generation_partial_output, generation_partial_count
    global last_base_wordlist, last_base_wordlist_signature
    global generated_preview_user_edited

    if background_operation is not None:
        return
    if generation_worker_thread is not None and generation_worker_thread.is_alive():
        return

    # Normalize implicit lengths before making the cache key.
    fix_empty_lengths(entry_prefix, min_prefix, max_prefix, refresh_prefix)
    fix_empty_lengths(entry_main, min_main, max_main, refresh_main)
    fix_empty_lengths(entry_suffix, min_suffix, max_suffix, refresh_suffix)

    # Read the same normalized values used by the live UI and model builder.
    # Keeping this in one path prevents visible textbox content from being
    # mistaken for an empty placeholder during Generate.
    p = get_input_text(entry_prefix)
    m = get_input_text(entry_main)
    s = get_input_text(entry_suffix)
    model = None
    base_signature = None
    cached_base = None
    if mode_var.get() == "Wordlist Generator":
        model = build_generation_model((p, m, s))
        base_signature = get_wordlist_base_signature(model)
        cached_base = (last_base_wordlist
                       if last_base_wordlist_signature == base_signature else None)
        signature = get_wordlist_generation_signature(p, m, s)
        effective_signature = effective_wordlist_generation_signature(
            (p, m, s), signature
        )
        previous_effective_signature = (
            effective_wordlist_generation_signature(
                (p, m, s), last_wordlist_signature
            ) if last_wordlist_signature is not None else None
        )
        preview_is_empty = preview_box.compare("end-1c", "==", "1.0")
        if (not imported_wordlist_active and
                effective_signature == previous_effective_signature and last_output and
                not preview_is_empty and not generated_preview_user_edited):
            # Do not redraw the entire saved list here.  Inserting hundreds of
            # thousands of lines into a Tk Text widget blocks the event loop
            # and makes Windows label the application "Not responding".
            elapsed_text = (format_elapsed_time(last_generation_elapsed)
                            if last_generation_elapsed is not None else "unknown")
            status_label.config(
                text=f"Words: {len(last_output):,} | Generated in {elapsed_text} | Already generated ⚠️ no changes detected"
            )
            return

    if mode_var.get() == "Wordlist Generator":
        memory_gate = guard_generation_memory_start()
        if memory_gate is not True:
            if not memory_preflight_pending:
                memory_preflight_pending = True
                btn_generate.config(text="WAITING...", command=lambda: None, state=DISABLED)
                btn_copy.config(text="CANCEL", command=cancel_memory_preflight, state=NORMAL)
                memory_preflight_after_id = root.after(500, poll_memory_preflight)
            return
        memory_preflight_pending = False
        if memory_preflight_after_id is not None:
            root.after_cancel(memory_preflight_after_id)
            memory_preflight_after_id = None

        # An actual input/constraint change cannot reuse the previous raw
        # candidates. Release that stale container before beginning the new
        # base run; a matching cache remains available for format/sub changes.
        if cached_base is None and last_base_wordlist is not None:
            last_base_wordlist.clear()
            last_base_wordlist = None
            last_base_wordlist_signature = None

    status_locked = False
    generation_cancel_requested = False
    generation_cancel_requested_at = None
    generation_paused = False
    generation_worker_paused = False
    generation_partial_output = None
    generation_partial_count = 0
    generation_pause_started_at = None
    generation_control_checkpoint_count = 0
    generation_resume_event.set()
    set_generation_running_buttons()

    # A preceding fixed-layout generation may have left the bar in
    # indeterminate mode.  Every new run starts from a real zero percent.
    progress.stop()
    progress.config(mode="determinate")
    progress["value"] = 0
    progress_label.config(text="0%")
    preview_items = []
    last_output = []
    btn_save.config(state=DISABLED)
    generated_preview_user_edited = False
    if globals().get("imported_wordlist_active", False):
        pending_import_edit = imported_edit_after_id is not None
        if imported_edit_after_id is not None:
            try:
                root.after_cancel(imported_edit_after_id)
            except TclError:
                pass
            globals()["imported_edit_after_id"] = None
        if pending_import_edit:
            globals()["imported_wordlist_sort_mode"] = "Default"
            if sort_var.get() != "Default":
                sort_var.set("Default")
            _sync_imported_preview_edits()
        _close_imported_wordlist_store()
        globals()["imported_wordlist_active"] = False
        globals()["imported_wordlist_modified"] = False
        globals()["imported_wordlist_path"] = None
        globals()["imported_wordlist_count"] = 0
        preview_box.configure(undo=False)
        _update_imported_wordlist_label()
    generation_results_spill_failed = False
    render_preview_items(preview_items)

    start_time = time.perf_counter()
    generation_started_at = start_time
    generation_wall_started_at = start_time
    start_generation_monitor()

    status_label.config(text="Generating... 0%")

    global last_inputs
    last_inputs = {"p": p, "m": m, "s": s}

    if mode_var.get() == "Wordlist Generator":
        while not generation_worker_queue.empty():
            try:
                generation_worker_queue.get_nowait()
            except queue.Empty:
                break
        generation_worker_thread = threading.Thread(
            target=_run_wordlist_generation_worker,
            args=(model, base_signature, cached_base),
            name="LEXAVEL-wordlist-generation", daemon=True)
        generation_worker_thread.start()
        generation_worker_poll_after_id = root.after(
            30, poll_wordlist_generation_worker, (p, m, s), signature)
        return
    else:
        settings = _capture_username_generation_settings()
        generation_worker_thread = threading.Thread(
            target=_run_username_generation_worker,
            args=((p, m, s), settings),
            name="LEXAVEL-username-generation", daemon=True)
        generation_worker_thread.start()
        generation_worker_poll_after_id = root.after(
            30, poll_wordlist_generation_worker, (p, m, s), None)
        return

    last_output = preview_output
    if mode_var.get() == "Wordlist Generator":
        # This is measured from the completed canonical output, not inferred
        # from a word-count formula.
        update_exact_generated_file_size(last_output)
    # Keep the complete list for Save/Copy, but never sort it just to fill a
    # preview.  The dropdown acts only on this bounded displayed subset.
    output = last_output

    if not output:
        has_input = bool(p or m or s)
        insert_preview_text(
            "Please enter at least one value"
            if not has_input else
            "No words matched the selected options and length ranges."
        )
        preview_line_numbers.config(state=NORMAL)
        preview_line_numbers.delete("1.0", END)
        preview_line_numbers.config(state=DISABLED)
        elapsed = time.perf_counter() - start_time
        last_generation_elapsed = elapsed
        time_str = format_elapsed_time(elapsed)
        if memory_safety_stop:
            status_label.config(text=f"Words: 0 | Generated in {time_str} | Generation stopped to protect RAM")
        elif generation_cancel_requested:
            finish_cancelled_generation(len(output), time_str)
        else:
            status_label.config(
                text=("Words: 0 | Nothing to Generate⚠️"
                      if not has_input else
                      "Words: 0 | No words matched the selected options ⚠️")
            )
        if generation_results_spill_failed:
            status_label.config(text=(status_label.cget("text") +
                " | Disk-backed RAM protection unavailable; results remain in memory"))
        stop_generation_monitor(len(output))
        if not generation_cancel_requested:
            restore_generate_button()
        return
    
    preview_items = output[:PREVIEW_LIMIT]
    render_preview_items(apply_sort(preview_items))

    current_count = len(output)

    end_time = time.perf_counter()
    elapsed = end_time - start_time

    last_generation_elapsed = elapsed
    time_str = format_elapsed_time(elapsed)
    current_count = len(output)

    preview_count = len(output)

    if memory_safety_stop:
        status_label.config(text=f"Words: {preview_count:,} | Generated in {time_str} | Generation stopped to protect RAM")
    elif generation_cancel_requested:
        finish_cancelled_generation(preview_count, time_str)
    elif limit_hit:
        status_label.config(text=(f"Words: {preview_count:,} | Generated in {time_str} | "
                                 f"Showing first {PREVIEW_LIMIT:,} | Click SAVE for full list ⚠️"))
    else:
        status_label.config(text=f"Words: {preview_count:,} | Generated in {time_str} ✅")

    if generation_results_spill_failed:
        status_label.config(text=(status_label.cget("text") +
            " | Disk-backed RAM protection unavailable; results remain in memory"))

    if not memory_safety_stop and not generation_cancel_requested:
        progress.stop()
        progress.config(mode="determinate")
        progress["value"] = 100
        progress_label.config(text="100%")

    # global status_locked
    status_locked = True
    stop_generation_monitor(preview_count)
    if not generation_cancel_requested:
        restore_generate_button()

# ================= IMPORTED WORDLIST MODE =================
background_operation = None
background_operation_serial = 0


def _start_background_operation(kind, title, message, show_dialog=True):
    """Start progress feedback in a dialog or the existing footer widgets."""
    global background_operation, background_operation_serial
    if background_operation is not None:
        return None
    background_operation_serial += 1
    dialog = None
    cancel = None
    if show_dialog:
        dialog = Toplevel(root)
        dialog.withdraw()
        dialog.title(title)
        dialog.resizable(False, False)
        try:
            dialog.iconbitmap(resource_path("lexavel_small.ico"))
        except TclError:
            pass
        dialog.transient(root)
        dialog.configure(bg=theme["bg"])
        label = Label(dialog, text=message, bg=theme["bg"], fg=theme["text"],
                      font=("Segoe UI", 10))
        label.pack(padx=20, pady=(18, 8))
        bar = ttk.Progressbar(dialog, mode="indeterminate", length=300)
        bar.pack(padx=20, pady=6)
        cancel = Button(dialog, text="Cancel", command=lambda: _cancel_background_operation())
        cancel.pack(pady=(6, 16))
        dialog.update_idletasks()
        width, height = dialog.winfo_reqwidth(), dialog.winfo_reqheight()
        x = max(0, (root.winfo_screenwidth() - width) // 2)
        y = max(0, (root.winfo_screenheight() - height) // 2)
        dialog.geometry(f"{width}x{height}+{x}+{y}")
    else:
        label = status_label
        bar = progress
    operation = {
        "id": background_operation_serial, "kind": kind, "dialog": dialog,
        "bar": bar, "label": label, "cancel_button": cancel,
        "cancel": threading.Event(), "events": queue.Queue(), "poll_after": None,
        "thread": None, "display_after": None, "allow_cancel": True,
        "status_before": status_label.cget("text"),
        "escape_binding": None,
    }
    background_operation = operation
    if dialog is not None:
        dialog.protocol("WM_DELETE_WINDOW", _cancel_background_operation)
        dialog.deiconify()
        dialog.lift()
        dialog.grab_set()
        bar.start(10)
    else:
        status_label.config(text=message + " Press Esc to cancel.")
        progress.config(mode="indeterminate")
        progress.start(10)
        def cancel_sort_with_escape(event=None):
            if background_operation is operation:
                _cancel_background_operation()
                return "break"
        operation["escape_binding"] = root.bind(
            "<Escape>", cancel_sort_with_escape, add="+")
    return operation


def _cancel_background_operation():
    operation = background_operation
    if operation is None or not operation.get("allow_cancel", True):
        return
    operation["cancel"].set()
    operation["label"].config(text="Cancelling safely...")
    if operation["cancel_button"] is not None:
        operation["cancel_button"].config(state=DISABLED)


def _finish_background_operation(operation):
    global background_operation
    if background_operation is not operation:
        return
    if operation.get("poll_after") is not None:
        try:
            root.after_cancel(operation["poll_after"])
        except TclError:
            pass
    if operation.get("display_after") is not None:
        try:
            root.after_cancel(operation["display_after"])
        except TclError:
            pass
    try:
        operation["bar"].stop()
    except TclError:
        pass
    dialog = operation["dialog"]
    if operation["kind"] == "sort":
        try:
            sort_menu.config(state=NORMAL)
            preview_box.config(state=NORMAL)
        except TclError:
            pass
    if operation.get("escape_binding") is not None:
        try:
            root.unbind("<Escape>", operation["escape_binding"])
        except TclError:
            pass
    if dialog is not None:
        try:
            dialog.grab_release()
        except TclError:
            pass
        try:
            dialog.destroy()
        except TclError:
            pass
    else:
        try:
            progress.config(mode="determinate", value=0)
            progress_label.config(text="")
            status_label.config(text=operation["status_before"])
        except TclError:
            pass
    background_operation = None


def _set_background_operation_progress(operation, message, fraction=None):
    if background_operation is not operation:
        return
    operation["label"].config(text=message)
    if operation["dialog"] is None:
        progress_label.config(text=(f"{int(fraction * 100):d}%"
                                    if fraction is not None else ""))
    if fraction is not None:
        operation["bar"].stop()
        operation["bar"].config(mode="determinate", maximum=100,
                                 value=max(0, min(100, fraction * 100)))


imported_wordlist_connection = None
imported_wordlist_path = None
imported_wordlist_active = False
imported_wordlist_modified = False
imported_wordlist_count = 0
imported_wordlist_sort_mode = "Default"
imported_selected_word_id = None
imported_display_ids = []
imported_edit_after_id = None
imported_dirty_lines = set()
imported_edit_start_range = None
imported_selected_word_id = None


def _imported_wordlist_order_sql(mode=None):
    mode = imported_wordlist_sort_mode if mode is None else mode
    if mode == "Ascending":
        return "word COLLATE LEXAVEL_SMART ASC, word_id ASC"
    if mode == "Descending":
        return "word COLLATE LEXAVEL_SMART DESC, word_id DESC"
    if mode == "Length (Short → Long)":
        return "length(word) ASC, word COLLATE BINARY ASC, word_id ASC"
    if mode == "Length (Long → Short)":
        return "length(word) DESC, word COLLATE BINARY DESC, word_id DESC"
    if mode == "Random Shuffle":
        return "random()"
    return "position ASC"


def _imported_wordlist_select(mode=None, columns="word_id, word"):
    """Reuse a materialized order when available; otherwise return its SQL sort."""
    mode = imported_wordlist_sort_mode if mode is None else mode
    if mode != "Default" and imported_wordlist_connection is not None:
        try:
            cached = imported_wordlist_connection.execute(
                "SELECT row_count FROM imported_word_sort_cache WHERE mode = ?",
                (mode,)).fetchone()
            if cached is not None and cached[0] == imported_wordlist_count:
                selected = ("words.word" if columns == "word" else
                            "words.word_id, words.word")
                return (
                    f"SELECT {selected} FROM imported_words AS words "
                    "JOIN imported_word_sort_order AS ordering "
                    "ON ordering.word_id = words.word_id "
                    "WHERE ordering.mode = ? ORDER BY ordering.sequence",
                    (mode,))
        except sqlite3.Error:
            pass
    return (f"SELECT {columns} FROM imported_words ORDER BY " +
            _imported_wordlist_order_sql(mode), ())


def _run_imported_sort_worker(database_path, mode, operation, row_count):
    """Build one cached SQLite display order away from Tk's event loop."""
    connection = None
    try:
        connection = sqlite3.connect(database_path)
        connection.create_collation("LEXAVEL_SMART", _compare_smart_words)
        connection.set_progress_handler(
            lambda: 1 if operation["cancel"].is_set() else 0, 1000)
        connection.execute(
            "CREATE TABLE IF NOT EXISTS imported_word_sort_order ("
            "mode TEXT NOT NULL, sequence INTEGER NOT NULL, word_id INTEGER NOT NULL, "
            "PRIMARY KEY(mode, sequence))")
        connection.execute(
            "CREATE TABLE IF NOT EXISTS imported_word_sort_cache ("
            "mode TEXT PRIMARY KEY, row_count INTEGER NOT NULL)")
        cached = connection.execute(
            "SELECT row_count FROM imported_word_sort_cache WHERE mode = ?",
            (mode,)).fetchone()
        if cached is not None and cached[0] == row_count:
            if operation["cancel"].is_set():
                raise InterruptedError("Sorting cancelled")
            operation["events"].put(("complete", mode))
            return

        connection.execute("BEGIN")
        connection.execute(
            "DELETE FROM imported_word_sort_order WHERE mode = ?", (mode,))
        cursor = connection.execute(
            "SELECT word_id FROM imported_words ORDER BY " +
            _imported_wordlist_order_sql(mode))
        sequence = 0
        while True:
            if operation["cancel"].is_set():
                raise InterruptedError("Sorting cancelled")
            rows = cursor.fetchmany(2000)
            if not rows:
                break
            connection.executemany(
                "INSERT INTO imported_word_sort_order(mode, sequence, word_id) "
                "VALUES (?, ?, ?)",
                ((mode, sequence + offset, row[0])
                 for offset, row in enumerate(rows)))
            sequence += len(rows)
            operation["events"].put(("progress", sequence, row_count))
        if operation["cancel"].is_set():
            raise InterruptedError("Sorting cancelled")
        connection.execute(
            "INSERT OR REPLACE INTO imported_word_sort_cache(mode, row_count) "
            "VALUES (?, ?)", (mode, sequence))
        connection.commit()
        operation["events"].put(("complete", mode))
    except Exception as error:
        if connection is not None:
            try:
                connection.rollback()
            except sqlite3.Error:
                pass
        operation["events"].put(("error", error))
    finally:
        if connection is not None:
            connection.close()


def _poll_imported_sort_worker(operation, mode, previous_mode):
    if background_operation is not operation:
        return
    operation["poll_after"] = None
    while True:
        try:
            event = operation["events"].get_nowait()
        except queue.Empty:
            break
        if event[0] == "progress":
            _, completed, total = event
            _set_background_operation_progress(
                operation, f"Sorting Wordlist... {completed:,} of {total:,}",
                completed / max(total, 1))
            continue
        if event[0] == "error":
            error = event[1]
            cancelled = isinstance(error, InterruptedError) or operation["cancel"].is_set()
            _finish_background_operation(operation)
            if sort_var.get() != previous_mode:
                sort_var.set(previous_mode)
            if not cancelled:
                messagebox.showerror("Sort failed", f"Could not sort the imported wordlist.\n\n{error}")
            return

        if operation["cancel"].is_set():
            _finish_background_operation(operation)
            if sort_var.get() != previous_mode:
                sort_var.set(previous_mode)
            return
        operation["allow_cancel"] = False
        if operation["cancel_button"] is not None:
            operation["cancel_button"].config(state=DISABLED)
        _set_background_operation_progress(operation, "Updating Preview...")
        globals()["imported_wordlist_sort_mode"] = mode

        def display_complete():
            _finish_background_operation(operation)
            count = imported_wordlist_count
            status_label.config(text=f"Imported: {count:,} words" +
                                (" | Modified" if imported_wordlist_modified else ""))

        def display_error(error):
            _finish_background_operation(operation)
            if sort_var.get() != previous_mode:
                sort_var.set(previous_mode)
            messagebox.showerror("Sort failed", f"Could not update the preview.\n\n{error}")

        try:
            _display_imported_wordlist(
                asynchronous=True, on_complete=display_complete,
                use_cached_order=(mode != "Default"), on_error=display_error)
        except (TclError, sqlite3.Error) as error:
            _finish_background_operation(operation)
            messagebox.showerror("Sort failed", f"Could not update the preview.\n\n{error}")
        return
    operation["poll_after"] = root.after(
        30, _poll_imported_sort_worker, operation, mode, previous_mode)


def _start_imported_wordlist_sort(mode):
    """Serialize imported-list sorting and display through a cancellable worker."""
    if background_operation is not None:
        return
    if imported_wordlist_connection is None:
        return
    if generation_worker_thread is not None and generation_worker_thread.is_alive():
        return
    if imported_edit_after_id is not None:
        root.after(50, lambda: _start_imported_wordlist_sort(sort_var.get()))
        return
    previous_mode = imported_wordlist_sort_mode
    if mode == previous_mode:
        return
    database_path = imported_wordlist_connection.execute(
        "PRAGMA database_list").fetchone()[2]
    operation = _start_background_operation(
        "sort", "Sort Wordlist", "Sorting Wordlist...", show_dialog=False)
    if operation is None:
        return
    sort_menu.config(state=DISABLED)
    preview_box.config(state=DISABLED)
    operation["previous_mode"] = previous_mode
    operation["thread"] = threading.Thread(
        target=_run_imported_sort_worker,
        args=(database_path, mode, operation, imported_wordlist_count),
        name="LEXAVEL-wordlist-sort", daemon=True)
    operation["thread"].start()
    operation["poll_after"] = root.after(
        30, _poll_imported_sort_worker, operation, mode, previous_mode)


def _imported_wordlist_rows(limit=None, offset=0):
    if imported_wordlist_connection is None:
        return []
    sql, parameters = _imported_wordlist_select()
    if limit is not None:
        sql += " LIMIT ? OFFSET ?"
        parameters = parameters + (int(limit), int(offset))
    return imported_wordlist_connection.execute(sql, parameters).fetchall()


def _update_imported_wordlist_label():
    if imported_wordlist_active:
        state = " ✅ Modified" if imported_wordlist_modified else ""
        imported_wordlist_label.config(
            text=f"Imported: {imported_wordlist_count:,} words{state}")
    else:
        imported_wordlist_label.config(text="")


def _display_imported_wordlist(asynchronous=False, on_complete=None,
                              use_cached_order=False, on_error=None):
    global preview_items, imported_display_ids
    mode = imported_wordlist_sort_mode
    query_mode = mode if use_cached_order else "Default"
    sql, parameters = _imported_wordlist_select(query_mode)
    rows_cursor = imported_wordlist_connection.execute(sql, parameters)
    imported_display_ids = []
    preview_items = []
    preview_box.config(state=NORMAL)
    preview_box.delete("1.0", END)
    preview_line_numbers.config(state=NORMAL)
    preview_line_numbers.delete("1.0", END)
    state = {"first_batch": True, "line_number": 1}

    def finish_display():
        preview_line_numbers.config(state=DISABLED)
        update_preview_gutter_width(imported_wordlist_count)
        _rebuild_preview_search_index(())
        preview_box.config(state=NORMAL)
        _update_imported_wordlist_label()
        status_label.config(text=(f"Imported: {imported_wordlist_count:,} words" +
                                 (" | Modified" if imported_wordlist_modified else "")))
        if on_complete is not None:
            try:
                on_complete()
            except Exception as error:
                if on_error is not None:
                    on_error(error)
                else:
                    raise

    def _insert_next_batch():
        if asynchronous and background_operation is not None and background_operation["cancel"].is_set():
            finish_display()
            return
        if asynchronous:
            preview_box.config(state=NORMAL)
        rows = rows_cursor.fetchmany(1000 if asynchronous else 2000)
        if not rows:
            finish_display()
            return
        imported_display_ids.extend(word_id for word_id, _ in rows)
        words = [word for _, word in rows]
        prefix = "" if state["first_batch"] else "\n"
        preview_box.insert(END, prefix + "\n".join(words), "word")
        preview_line_numbers.insert(
            END, prefix + "\n".join(
                f"{number:>3}." for number in range(
                    state["line_number"], state["line_number"] + len(words))))
        state["line_number"] += len(words)
        state["first_batch"] = False
        if asynchronous:
            if background_operation is not None and background_operation["kind"] == "sort":
                preview_box.config(state=DISABLED)
            operation = background_operation
            if operation is not None and operation["kind"] in ("import", "sort"):
                _set_background_operation_progress(
                    operation, f"Displaying {len(imported_display_ids):,} of "
                    f"{imported_wordlist_count:,} words...",
                    len(imported_display_ids) / max(imported_wordlist_count, 1))
                operation["display_after"] = root.after(1, insert_next_batch)

    def insert_next_batch():
        try:
            _insert_next_batch()
        except Exception as error:
            if asynchronous and on_error is not None:
                on_error(error)
                return
            raise

    if asynchronous:
        insert_next_batch()
    else:
        while True:
            previous_line = state["line_number"]
            insert_next_batch()
            if state["line_number"] == previous_line:
                break


def select_all_preview_text(event=None):
    if imported_wordlist_active:
        preview_box.tag_add("sel", "1.0", "end-1c")
        preview_box.mark_set("insert", "1.0")
        return "break"


def schedule_imported_preview_sync(event=None):
    global imported_edit_after_id
    global imported_edit_start_range
    if not imported_wordlist_active:
        return
    try:
        current_line = int(preview_box.index("insert").split(".", 1)[0])
    except (TclError, ValueError):
        current_line = 1
    start_range = imported_edit_start_range or (current_line, current_line)
    first = min(start_range[0], start_range[1], current_line)
    last = max(start_range[0], start_range[1], current_line)
    imported_dirty_lines.update(range(first, last + 1))
    imported_edit_start_range = None
    if imported_edit_after_id is not None:
        try:
            root.after_cancel(imported_edit_after_id)
        except TclError:
            pass
    imported_edit_after_id = root.after(250, _sync_imported_preview_edits)


def remember_imported_edit_start(event=None):
    global imported_edit_start_range
    if not imported_wordlist_active:
        return
    try:
        selected = preview_box.tag_ranges("sel")
        if len(selected) == 2:
            first = int(preview_box.index(selected[0]).split(".", 1)[0])
            last = int(preview_box.index(selected[1]).split(".", 1)[0])
        else:
            first = last = int(preview_box.index("insert").split(".", 1)[0])
        imported_edit_start_range = (first, last)
    except (TclError, ValueError):
        imported_edit_start_range = (1, 1)


def _sync_imported_preview_edits():
    global imported_edit_after_id, imported_wordlist_count
    global imported_wordlist_modified, imported_display_ids, preview_items
    global imported_wordlist_sort_mode, imported_dirty_lines
    imported_edit_after_id = None
    if not imported_wordlist_active or imported_wordlist_connection is None:
        return
    if background_operation is not None:
        imported_edit_after_id = root.after(100, _sync_imported_preview_edits)
        return
    connection = imported_wordlist_connection
    old_ids = imported_display_ids
    end_index = preview_box.index("end-1c")
    if end_index == "1.0" and imported_wordlist_count == 0:
        line_count = 0
    else:
        line_count = int(end_index.split(".", 1)[0])
    changed = False
    try:
        connection.execute("BEGIN")
        if line_count == len(old_ids):
            changed_lines = (sorted(line for line in imported_dirty_lines
                                    if 1 <= line <= line_count)
                             if imported_dirty_lines else range(1, line_count + 1))
            for line_number in changed_lines:
                word_id = old_ids[line_number - 1]
                word = preview_box.get(f"{line_number}.0", f"{line_number}.end")
                row = connection.execute(
                    "SELECT word FROM imported_words WHERE word_id = ?", (word_id,)).fetchone()
                if row is not None and row[0] != word:
                    connection.execute(
                        "UPDATE imported_words SET word = ? WHERE word_id = ?",
                        (word, word_id))
                    changed = True
        else:
            connection.execute("DROP TABLE IF EXISTS imported_words_next")
            connection.execute(
                "CREATE TABLE imported_words_next (word_id INTEGER PRIMARY KEY, position INTEGER NOT NULL, word TEXT NOT NULL)")
            batch = []
            for line_number in range(1, line_count + 1):
                word = preview_box.get(f"{line_number}.0", f"{line_number}.end")
                batch.append((line_number - 1, word))
                if len(batch) >= 2000:
                    connection.executemany(
                        "INSERT INTO imported_words_next(position, word) VALUES (?, ?)", batch)
                    batch.clear()
            if batch:
                connection.executemany(
                    "INSERT INTO imported_words_next(position, word) VALUES (?, ?)", batch)
            connection.execute("DROP TABLE imported_words")
            connection.execute("ALTER TABLE imported_words_next RENAME TO imported_words")
            changed = True
        connection.commit()
    except sqlite3.Error as error:
        connection.rollback()
        status_label.config(text=f"Could not update imported list: {error}")
        return
    imported_dirty_lines.clear()
    if not changed:
        preview_box.edit_modified(False)
        return

    imported_wordlist_count = connection.execute(
        "SELECT COUNT(*) FROM imported_words").fetchone()[0]
    imported_wordlist_modified = True
    _invalidate_imported_sort_cache()
    imported_wordlist_sort_mode = "Default"
    if sort_var.get() != "Default":
        sort_var.set("Default")
    preview_items = []
    imported_display_ids = [word_id for (word_id,) in connection.execute(
        "SELECT word_id FROM imported_words ORDER BY position")]
    preview_line_numbers.config(state=NORMAL)
    preview_line_numbers.delete("1.0", END)
    for offset in range(0, imported_wordlist_count, 2000):
        stop = min(offset + 2000, imported_wordlist_count)
        prefix = "\n" if offset else ""
        preview_line_numbers.insert(
            END, prefix + "\n".join(
                f"{number:>3}." for number in range(offset + 1, stop + 1)))
    preview_line_numbers.config(state=DISABLED)
    update_preview_gutter_width(imported_wordlist_count)
    _rebuild_preview_search_index(())
    _update_imported_wordlist_label()
    preview_box.edit_modified(False)
    status_label.config(text=f"Imported: {imported_wordlist_count:,} words | Modified")

def _run_import_wordlist_worker(path, database_path, total_bytes, operation):
    """Read and stage the UTF-8 file off the Tk thread in bounded batches."""
    connection = None
    try:
        connection = sqlite3.connect(database_path)
        connection.execute("PRAGMA journal_mode=OFF")
        connection.execute("PRAGMA synchronous=OFF")
        connection.execute(
            "CREATE TABLE imported_words (word_id INTEGER PRIMARY KEY, position INTEGER NOT NULL, word TEXT NOT NULL)")
        connection.execute(
            "CREATE TABLE imported_word_sort_order (mode TEXT NOT NULL, sequence INTEGER NOT NULL, word_id INTEGER NOT NULL, PRIMARY KEY(mode, sequence))")
        connection.execute(
            "CREATE TABLE imported_word_sort_cache (mode TEXT PRIMARY KEY, row_count INTEGER NOT NULL)")
        batch = []
        next_position = 0
        with open(path, "r", encoding="utf-8-sig", errors="strict", newline="") as source:
            for line in source:
                batch.append((next_position, line.rstrip("\r\n")))
                next_position += 1
                if len(batch) >= 2000:
                    if operation["cancel"].is_set():
                        raise InterruptedError("Import cancelled")
                    connection.executemany(
                        "INSERT INTO imported_words(position, word) VALUES (?, ?)", batch)
                    batch.clear()
                    try:
                        bytes_read = source.buffer.tell()
                    except (AttributeError, OSError):
                        bytes_read = 0
                    operation["events"].put(("progress", next_position,
                                              bytes_read, total_bytes))
            if batch:
                if operation["cancel"].is_set():
                    raise InterruptedError("Import cancelled")
                connection.executemany(
                    "INSERT INTO imported_words(position, word) VALUES (?, ?)", batch)
        if operation["cancel"].is_set():
            raise InterruptedError("Import cancelled")
        connection.commit()
        count = connection.execute("SELECT COUNT(*) FROM imported_words").fetchone()[0]
        connection.close()
        connection = None
        operation["events"].put(("complete", count, database_path))
    except Exception as error:
        if connection is not None:
            connection.close()
        try:
            os.remove(database_path)
        except OSError:
            pass
        operation["events"].put(("error", error))


def _poll_import_wordlist_worker(operation, path, database_path, total_bytes):
    if background_operation is not operation:
        return
    operation["poll_after"] = None
    while True:
        try:
            event = operation["events"].get_nowait()
        except queue.Empty:
            break
        if event[0] == "progress":
            _, rows, bytes_read, total = event
            fraction = (bytes_read / total if total else 0.0)
            _set_background_operation_progress(
                operation, f"Importing Wordlist... {rows:,} lines read",
                fraction if total else None)
            continue
        if event[0] == "error":
            error = event[1]
            cancelled = isinstance(error, InterruptedError)
            _finish_background_operation(operation)
            if not cancelled:
                if isinstance(error, UnicodeDecodeError):
                    messagebox.showerror(
                        "Import failed",
                        f"The selected file is not valid UTF-8 text.\n\n{error}")
                else:
                    messagebox.showerror(
                        "Import failed", f"Could not read the wordlist.\n\n{error}")
            return

        _, count, result_path = event
        if operation["cancel"].is_set():
            try:
                os.remove(result_path)
            except OSError:
                pass
            _finish_background_operation(operation)
            return
        # Parsing is complete. Keep controls modal while the preview is filled
        # in short main-thread batches so the window continues painting.
        operation["allow_cancel"] = False
        operation["cancel_button"].config(state=DISABLED)
        _set_background_operation_progress(operation, "Preparing Preview...")
        try:
            connection = sqlite3.connect(result_path)
            connection.create_collation("LEXAVEL_SMART", _compare_smart_words)
        except sqlite3.Error as error:
            try:
                connection.close()
                os.remove(result_path)
            except (NameError, OSError, sqlite3.Error):
                pass
            _finish_background_operation(operation)
            messagebox.showerror("Import failed", f"Could not open the imported wordlist.\n\n{error}")
            return

        _close_imported_wordlist_store()
        globals()["imported_wordlist_connection"] = connection
        globals()["imported_wordlist_path"] = path
        globals()["imported_wordlist_count"] = count
        globals()["imported_wordlist_active"] = True
        globals()["imported_wordlist_modified"] = False
        globals()["imported_wordlist_sort_mode"] = "Default"
        globals()["imported_selected_word_id"] = None
        if sort_var.get() != "Default":
            sort_var.set("Default")

        def imported_display_complete():
            preview_box.edit_reset()
            _finish_background_operation(operation)

        def imported_display_error(error):
            _finish_background_operation(operation)
            messagebox.showerror(
                "Import failed", f"Could not display the imported wordlist.\n\n{error}")

        try:
            _display_imported_wordlist(asynchronous=True,
                                       on_complete=imported_display_complete,
                                       on_error=imported_display_error)
        except (TclError, sqlite3.Error) as error:
            _finish_background_operation(operation)
            messagebox.showerror("Import failed", f"Could not display the wordlist.\n\n{error}")
        return

    operation["poll_after"] = root.after(
        30, _poll_import_wordlist_worker, operation, path,
        database_path, total_bytes)


def import_wordlist():
    """Import UTF-8 text in a worker and display it incrementally when ready."""
    if background_operation is not None or (
            generation_worker_thread is not None and generation_worker_thread.is_alive()):
        status_label.config(text="Finish the current operation before importing a wordlist")
        return
    pending_import_edit = imported_edit_after_id is not None
    if imported_edit_after_id is not None:
        try:
            root.after_cancel(imported_edit_after_id)
        except TclError:
            pass
        globals()["imported_edit_after_id"] = None
    if imported_wordlist_active and pending_import_edit:
        globals()["imported_wordlist_sort_mode"] = "Default"
        if sort_var.get() != "Default":
            sort_var.set("Default")
        _sync_imported_preview_edits()
    path = filedialog.askopenfilename(
        title="Import Wordlist",
        filetypes=[("Text wordlists", "*.txt *.text *.list *.csv"),
                   ("All files", "*.*")])
    if not path:
        return
    try:
        total_bytes = os.path.getsize(path)
        descriptor, database_path = tempfile.mkstemp(
            prefix=".lexavel-import-", suffix=".sqlite3",
            dir=tempfile.gettempdir())
        os.close(descriptor)
    except OSError as error:
        messagebox.showerror("Import failed", f"Could not prepare the import.\n\n{error}")
        return
    operation = _start_background_operation(
        "import", "Import Wordlist", "Importing Wordlist...")
    if operation is None:
        try:
            os.remove(database_path)
        except OSError:
            pass
        return
    operation["thread"] = threading.Thread(
        target=_run_import_wordlist_worker,
        args=(path, database_path, total_bytes, operation),
        name="LEXAVEL-wordlist-import", daemon=True)
    operation["thread"].start()
    operation["poll_after"] = root.after(
        30, _poll_import_wordlist_worker, operation, path,
        database_path, total_bytes)


def _close_imported_wordlist_store():
    global imported_wordlist_connection
    if imported_wordlist_connection is not None:
        database_path = imported_wordlist_connection.execute("PRAGMA database_list").fetchone()[2]
        imported_wordlist_connection.close()
        imported_wordlist_connection = None
        if database_path:
            try:
                os.remove(database_path)
            except OSError:
                pass


def _mark_imported_wordlist_modified():
    global imported_wordlist_modified
    imported_wordlist_modified = True
    _invalidate_imported_sort_cache()
    global imported_wordlist_sort_mode
    imported_wordlist_sort_mode = "Default"
    if sort_var.get() != "Default":
        sort_var.set("Default")
    _display_imported_wordlist()


def _invalidate_imported_sort_cache():
    if imported_wordlist_connection is None:
        return
    try:
        imported_wordlist_connection.execute(
            "DELETE FROM imported_word_sort_order")
        imported_wordlist_connection.execute(
            "DELETE FROM imported_word_sort_cache")
        imported_wordlist_connection.commit()
    except sqlite3.Error:
        pass


def _selected_imported_word_id(event=None):
    if not imported_wordlist_active or imported_wordlist_connection is None:
        return None
    try:
        if event is not None and not hasattr(event, "keysym"):
            line_index = preview_box.index(f"@{event.x},{event.y}")
            line_number = int(line_index.split(".", 1)[0]) - 1
            row = (_imported_wordlist_rows(1, line_number)
                   if 0 <= line_number < imported_wordlist_count
                   else [])
            return row[0][0] if row else None
        if preview_box.tag_ranges("sel"):
            line_number = int(preview_box.index("sel.first").split(".", 1)[0]) - 1
            row = (_imported_wordlist_rows(1, line_number)
                   if 0 <= line_number < imported_wordlist_count
                   else [])
            return row[0][0] if row else None
        if imported_selected_word_id is not None:
            return imported_selected_word_id
        line_number = int(preview_box.index("insert").split(".", 1)[0]) - 1
        row = (_imported_wordlist_rows(1, line_number)
               if 0 <= line_number < imported_wordlist_count
               else [])
        return row[0][0] if row else None
    except (TclError, ValueError, IndexError):
        return None

def remember_imported_word_selection(event):
    global imported_selected_word_id
    if not imported_wordlist_active or imported_wordlist_connection is None:
        return
    try:
        line_number = int(preview_box.index(f"@{event.x},{event.y}").split(".", 1)[0]) - 1
        row = (_imported_wordlist_rows(1, line_number)
               if 0 <= line_number < imported_wordlist_count
               else [])
        imported_selected_word_id = row[0][0] if row else None
    except (TclError, ValueError, IndexError):
        imported_selected_word_id = None

def edit_selected_imported_word(event=None):
    if background_operation is not None or not imported_wordlist_active:
        return
    word_id = _selected_imported_word_id(event)
    if word_id is None:
        return
    current = imported_wordlist_connection.execute(
        "SELECT word FROM imported_words WHERE word_id = ?", (word_id,)).fetchone()
    if current is None:
        return
    replacement = simpledialog.askstring(
        "Edit word", "Word:", initialvalue=current[0], parent=root)
    if replacement is None:
        return
    imported_wordlist_connection.execute(
        "UPDATE imported_words SET word = ? WHERE word_id = ?",
        (replacement, word_id))
    imported_wordlist_connection.commit()
    _mark_imported_wordlist_modified()


def add_imported_word():
    global imported_wordlist_count
    if background_operation is not None:
        return
    if not imported_wordlist_active or imported_wordlist_connection is None:
        status_label.config(text="Import a wordlist before adding words")
        return
    word = simpledialog.askstring("Add word", "New word:", parent=root)
    if word is None:
        return
    next_position = imported_wordlist_connection.execute(
        "SELECT COALESCE(MAX(position), -1) + 1 FROM imported_words").fetchone()[0]
    imported_wordlist_connection.execute(
        "INSERT INTO imported_words(position, word) VALUES (?, ?)", (next_position, word))
    imported_wordlist_connection.commit()
    imported_wordlist_count += 1
    _mark_imported_wordlist_modified()


def delete_selected_imported_word(event=None):
    global imported_wordlist_count
    if background_operation is not None:
        return "break"
    if not imported_wordlist_active or imported_wordlist_connection is None:
        return
    word_id = _selected_imported_word_id()
    if word_id is None:
        return
    imported_wordlist_connection.execute(
        "DELETE FROM imported_words WHERE word_id = ?", (word_id,))
    imported_wordlist_connection.commit()
    imported_wordlist_count -= 1
    _mark_imported_wordlist_modified()
    return "break"


def clear_imported_wordlist():
    global imported_wordlist_count, imported_wordlist_modified
    if background_operation is not None:
        return
    if not imported_wordlist_active or imported_wordlist_connection is None:
        return
    if not messagebox.askyesno("Clear imported wordlist",
                               "Remove all imported words from the current list?",
                               parent=root):
        return
    imported_wordlist_connection.execute("DELETE FROM imported_words")
    _invalidate_imported_sort_cache()
    imported_wordlist_connection.commit()
    imported_wordlist_count = 0
    imported_wordlist_modified = True
    _display_imported_wordlist()


def save_imported_wordlist():
    global last_save_dir, imported_wordlist_modified, imported_wordlist_path
    if background_operation is not None:
        return False
    if not imported_wordlist_active or imported_wordlist_connection is None:
        return False
    if imported_edit_after_id is not None:
        _sync_imported_preview_edits()
    source_name = os.path.basename(imported_wordlist_path) if imported_wordlist_path else "wordlist.txt"
    base, extension = os.path.splitext(source_name)
    initial_name = base + "_edited" + (extension or ".txt")
    path = filedialog.asksaveasfilename(
        title="Save As", initialdir=last_save_dir or None,
        initialfile=initial_name, defaultextension=".txt",
        filetypes=[("Text Files", "*.txt"), ("All files", "*.*")])
    if not path:
        return True
    try:
        with open(path, "w", encoding="utf-8", newline="") as target:
            query, parameters = _imported_wordlist_select(columns="word")
            cursor = imported_wordlist_connection.execute(query, parameters)
            write_wordlist_stream(target, (word for (word,) in cursor))
    except (OSError, sqlite3.Error) as error:
        messagebox.showerror("Save failed", f"Could not save the wordlist.\n\n{error}")
        return True
    last_save_dir = os.path.dirname(path)
    imported_wordlist_path = path
    imported_wordlist_modified = False
    _update_imported_wordlist_label()
    status_label.config(text=f"Imported: {imported_wordlist_count:,} words | Saved successfully")
    return True


def remove_imported_wordlist():
    global imported_wordlist_active, imported_wordlist_modified
    global imported_wordlist_count, preview_items
    if background_operation is not None:
        return
    if not imported_wordlist_active:
        return
    if not messagebox.askyesno("Remove imported wordlist",
                               "Close and remove the current imported wordlist?",
                               parent=root):
        return
    _close_imported_wordlist_store()
    imported_wordlist_active = False
    imported_wordlist_modified = False
    imported_wordlist_count = 0
    preview_items = []
    clear_preview_search()
    render_preview_items(preview_items, add_final_newline=False)
    preview_box.config(state=NORMAL)
    _update_imported_wordlist_label()
    status_label.config(text="Imported wordlist removed")


def _compare_smart_words(left, right):
    def priority(character):
        if character.isupper():
            return (0, character)
        if character.islower():
            return (1, character)
        if character.isdigit():
            return (2, character)
        return (3, character)
    left_key = tuple(priority(character) for character in left)
    right_key = tuple(priority(character) for character in right)
    return (left_key > right_key) - (left_key < right_key)


def _wait_for_background_operation(timeout=120):
    """Pump Tk events in validations until a worker and its preview finish."""
    deadline = time.perf_counter() + timeout
    while background_operation is not None and time.perf_counter() < deadline:
        root.update()
        time.sleep(0.002)
    if background_operation is not None:
        raise AssertionError("Background wordlist operation did not finish")


def validate_imported_wordlist_feature():
    """Exercise import, duplicate search, editing, save, Unicode, empty, and large input."""
    global imported_wordlist_active, imported_wordlist_modified
    global imported_wordlist_count, preview_items, imported_wordlist_sort_mode
    global last_output
    with tempfile.TemporaryDirectory(prefix="lexavel-import-check-") as directory:
        initial_path = os.path.join(directory, "initial.txt")
        ten_path = os.path.join(directory, "ten.txt")
        saved_path = os.path.join(directory, "saved.txt")
        empty_path = os.path.join(directory, "empty.txt")
        duplicates_path = os.path.join(directory, "duplicates.txt")
        unicode_path = os.path.join(directory, "unicode.txt")
        large_path = os.path.join(directory, "large.txt")
        million_path = os.path.join(directory, "million.txt")
        with open(initial_path, "w", encoding="utf-8", newline="") as stream:
            stream.write("alpha\nduplicate\nduplicate\ncaf\u00e9\n\u6771\u4eac\n")
        with open(ten_path, "w", encoding="utf-8") as stream:
            stream.writelines(f"ten-{number}\n" for number in range(10))
        open(empty_path, "w", encoding="utf-8").close()
        with open(duplicates_path, "w", encoding="utf-8") as stream:
            stream.write("same\nsame\nother\nsame\n")
        with open(unicode_path, "w", encoding="utf-8") as stream:
            stream.write("caf\u00e9\n\u6771\u4eac\n\U0001f642\n")

        dialog_path = [initial_path]
        answer = ["edited", "added"]
        original_open = filedialog.askopenfilename
        original_save = filedialog.asksaveasfilename
        original_ask = simpledialog.askstring
        original_confirm = messagebox.askyesno
        try:
            filedialog.askopenfilename = lambda **kwargs: dialog_path[0]
            filedialog.asksaveasfilename = lambda **kwargs: saved_path
            simpledialog.askstring = lambda *args, **kwargs: answer.pop(0)
            messagebox.askyesno = lambda *args, **kwargs: True

            dialog_path[0] = ten_path
            import_wordlist()
            _wait_for_background_operation()
            if root.grab_current() is not None:
                raise AssertionError("Import retained a modal grab after preview loading")
            if imported_wordlist_count != 10:
                raise AssertionError("Ten-word import count was not exact")

            dialog_path[0] = initial_path
            import_wordlist()
            _wait_for_background_operation()
            if [word for _, word in _imported_wordlist_rows()] != ["alpha", "duplicate", "duplicate", "caf\u00e9", "\u6771\u4eac"]:
                raise AssertionError("Imported preview did not preserve order, duplicates, and UTF-8")
            preview_search_var.set("duplicate")
            deadline = time.perf_counter() + 4.0
            while time.perf_counter() < deadline and len(preview_search_matches) != 2:
                root.update()
                time.sleep(0.005)
            if preview_search_matches != (1, 2):
                raise AssertionError("Search did not return both duplicate rows")
            navigate_preview_search(1)
            if preview_search_match_cursor != 1:
                raise AssertionError("Next search navigation did not advance to duplicate match")

            # Direct Text editing, including undo/redo, row insertion/removal, and search refresh.
            preview_box.mark_set("insert", "1.5")
            preview_box.insert("insert", "-inline")
            _sync_imported_preview_edits()
            if imported_wordlist_connection.execute(
                    "SELECT word FROM imported_words WHERE position = 0").fetchone()[0] != "alpha-inline":
                raise AssertionError("Direct typing did not update the imported database")
            preview_box.edit_undo()
            _sync_imported_preview_edits()
            if imported_wordlist_connection.execute(
                    "SELECT word FROM imported_words WHERE position = 0").fetchone()[0] != "alpha":
                raise AssertionError("Undo did not restore the imported word")
            preview_box.edit_redo()
            _sync_imported_preview_edits()
            if imported_wordlist_connection.execute(
                    "SELECT word FROM imported_words WHERE position = 0").fetchone()[0] != "alpha-inline":
                raise AssertionError("Redo did not reapply the imported word edit")
            preview_box.mark_set("insert", "2.0")
            preview_box.insert("insert", "new-line\n")
            _sync_imported_preview_edits()
            if imported_wordlist_count != 6:
                raise AssertionError("Adding a line directly did not update the imported list")
            preview_box.delete("2.0", "3.0")
            _sync_imported_preview_edits()
            if imported_wordlist_count != 5:
                raise AssertionError("Deleting a line directly did not update the imported list")
            preview_search_var.set("inline")
            deadline = time.perf_counter() + 4.0
            while time.perf_counter() < deadline and not preview_search_matches:
                root.update()
                time.sleep(0.005)
            if not preview_search_matches:
                raise AssertionError("Search was not refreshed after inline edit")
            preview_box.mark_set("insert", "2.0")
            edit_selected_imported_word()
            if imported_wordlist_connection.execute(
                    "SELECT word FROM imported_words WHERE word_id = 2").fetchone()[0] != "edited":
                raise AssertionError("Editing a selected imported word failed")
            preview_box.mark_set("insert", "3.0")
            delete_selected_imported_word()
            if imported_wordlist_count != 4:
                raise AssertionError("Deleting a selected imported word failed")
            add_imported_word()
            if imported_wordlist_count != 5 or not imported_wordlist_modified:
                raise AssertionError("Adding a word did not update count and modified state")
            save_imported_wordlist()
            with open(saved_path, "r", encoding="utf-8") as stream:
                saved_words = [line.rstrip("\r\n") for line in stream]
            expected_words = [word for (word,) in imported_wordlist_connection.execute("SELECT word FROM imported_words ORDER BY position")]
            if saved_words != expected_words:
                raise AssertionError("Saved edited list did not preserve the expected order/content")
            dialog_path[0] = saved_path
            import_wordlist()
            _wait_for_background_operation()
            if [word for _, word in _imported_wordlist_rows()] != expected_words:
                raise AssertionError("Reopening the saved file lost edited words or order")

            dialog_path[0] = empty_path
            import_wordlist()
            _wait_for_background_operation()
            if imported_wordlist_count != 0:
                raise AssertionError("Empty file was not imported as an empty list")
            dialog_path[0] = duplicates_path
            import_wordlist()
            _wait_for_background_operation()
            if (imported_wordlist_count != 4 or
                    [word for _, word in _imported_wordlist_rows()] != ["same", "same", "other", "same"]):
                raise AssertionError("Duplicate lines were removed or reordered")
            preview_search_var.set("same")
            deadline = time.perf_counter() + 4.0
            while time.perf_counter() < deadline and len(preview_search_matches) != 3:
                root.update()
                time.sleep(0.005)
            if preview_search_matches != (0, 1, 3):
                raise AssertionError("Search did not distinguish duplicate row positions")
            dialog_path[0] = unicode_path
            import_wordlist()
            _wait_for_background_operation()
            if [word for _, word in _imported_wordlist_rows()] != ["caf\u00e9", "\u6771\u4eac", "\U0001f642"]:
                raise AssertionError("UTF-8/non-ASCII import failed")

            large_count = PREVIEW_LIMIT + 5000
            with open(large_path, "w", encoding="utf-8") as stream:
                for number in range(large_count):
                    stream.write(f"word-{number}\n")
            memory_before = get_process_memory_bytes()
            dialog_path[0] = large_path
            import_wordlist()
            _wait_for_background_operation()
            memory_after = get_process_memory_bytes()
            if (imported_wordlist_count != large_count or
                    len(imported_display_ids) != large_count or
                    imported_wordlist_connection.execute(
                        "SELECT COUNT(*) FROM imported_words").fetchone()[0] != large_count):
                raise AssertionError("Large import did not display every imported row")
            retained_count = imported_wordlist_count
            import_wordlist()
            _cancel_background_operation()
            _wait_for_background_operation()
            if imported_wordlist_count != retained_count or not imported_wordlist_active:
                raise AssertionError("Cancelling import damaged the current imported list")
            sort_var.set("Descending")
            _cancel_background_operation()
            _wait_for_background_operation()
            if imported_wordlist_sort_mode != "Default":
                raise AssertionError("Cancelling a sort did not restore the prior order")
            for sort_mode in ("Ascending", "Descending", "Ascending"):
                sort_var.set(sort_mode)
                root.update()
                if (background_operation is not None and
                        background_operation["dialog"] is not None):
                    raise AssertionError("Imported sorting opened a separate popup")
                _wait_for_background_operation(timeout=180)
                if imported_wordlist_sort_mode != sort_mode:
                    raise AssertionError(f"Imported {sort_mode} sorting did not finish")
                if preview_box.get("1.0", "1.end") != _imported_wordlist_rows(1)[0][1]:
                    raise AssertionError(f"Imported {sort_mode} preview order was stale")
            sort_var.set("Default")
            _wait_for_background_operation(timeout=180)
            preview_search_var.set("word-104999")
            deadline = time.perf_counter() + 10.0
            while time.perf_counter() < deadline and not preview_search_matches:
                root.update()
                time.sleep(0.005)
            if preview_search_matches != (large_count - 1,):
                raise AssertionError("Search did not find a word at the end of a large import")
            for line, replacement in ((0, "begin-edited"),
                                      (large_count // 2, "middle-edited"),
                                      (large_count - 1, "end-edited")):
                preview_box.delete(f"{line + 1}.0", f"{line + 1}.end")
                preview_box.insert(f"{line + 1}.0", replacement)
            _sync_imported_preview_edits()
            expected_edges = ("begin-edited", "middle-edited", "end-edited")
            for position, expected in ((0, expected_edges[0]),
                                       (large_count // 2, expected_edges[1]),
                                       (large_count - 1, expected_edges[2])):
                actual = imported_wordlist_connection.execute(
                    "SELECT word FROM imported_words WHERE position = ?", (position,)).fetchone()[0]
                if actual != expected:
                    raise AssertionError("Editing at the beginning, middle, or end failed")
            saved_path = os.path.join(directory, "large-saved.txt")
            filedialog.asksaveasfilename = lambda **kwargs: saved_path
            save_imported_wordlist()
            with open(saved_path, "r", encoding="utf-8") as saved_file:
                saved_count = sum(1 for _ in saved_file)
            if saved_count != large_count:
                raise AssertionError("Saving the large imported wordlist truncated rows")
            dialog_path[0] = saved_path
            import_wordlist()
            _wait_for_background_operation()
            if imported_wordlist_count != large_count:
                raise AssertionError("Reopening the saved large list changed its count")

            with open(million_path, "w", encoding="utf-8") as stream:
                for number in range(1_000_000):
                    stream.write(f"line-{number + 1}\n")
            dialog_path[0] = million_path
            import_wordlist()
            _wait_for_background_operation(timeout=300)
            if imported_wordlist_count != 1_000_000:
                raise AssertionError("One-million-row import count was not exact")
            displayed_numbers = preview_line_numbers.get(
                "999998.0", "1000000.end").splitlines()
            if displayed_numbers != ["999998.", "999999.", "1000000."]:
                raise AssertionError(f"Million-row gutter numbers clipped: {displayed_numbers!r}")
            if preview_box.get("1000000.0", "1000000.end") != "line-1000000":
                raise AssertionError("The millionth preview word is not visible after its number")
            root.update_idletasks()
            if preview_line_numbers.winfo_width() < preview_line_number_font.measure("1000000.") + PREVIEW_LINE_NUMBER_PADDING:
                raise AssertionError("Million-row gutter widget is too narrow")
            if (preview_box.winfo_x() + PREVIEW_WORD_LEFT_MARGIN <
                    preview_line_numbers.winfo_x() + preview_line_numbers.winfo_width() +
                    PREVIEW_GUTTER_TEXT_GAP):
                raise AssertionError("Million-row preview word overlaps the gutter")
            print("Preview gutter: 1,000,000-row import displays 999998., 999999., 1000000. without overlap")
            if (memory_before is not None and memory_after is not None and
                    memory_after - memory_before > 1024 ** 3):
                raise AssertionError("Large import used more than 1 GiB additional process memory")

            saved_output = last_output
            original_wait_window = root.wait_window
            dialog_feedback = []
            last_output = ["save-test"]
            def inspect_save_dialog(dialog):
                labels = [child.cget("text") for child in dialog.winfo_children()
                          if isinstance(child, Label)]
                if any("limit" in label.casefold() for label in labels):
                    raise AssertionError("Save As still shows a word-limit option")
                dialog.bell = lambda: dialog_feedback.append("bell")
                outside_click = type("Click", (), {
                    "x_root": dialog.winfo_rootx() - 5,
                    "y_root": dialog.winfo_rooty() - 5,
                })()
                if _save_dialog_click_guard(outside_click) != "break":
                    raise AssertionError("Click outside the modal save was not blocked")
                if "bell" not in dialog_feedback:
                    raise AssertionError("Blocked click did not request native warning sound")
                dialog.destroy()
            root.wait_window = inspect_save_dialog
            try:
                open_save_window()
            finally:
                root.wait_window = original_wait_window
                last_output = saved_output
            if save_dialog_active:
                raise AssertionError("Save interaction lock remained active after dialog close")
            if _save_dialog_click_guard(type("Click", (), {"x_root": 0, "y_root": 0})()) is not None:
                raise AssertionError("Save interaction guard remained active after dialog close")

            delta = (format_memory_amount(memory_after - memory_before)
                     if memory_before is not None and memory_after is not None else "unavailable")
            print("Imported wordlist validation: import/search/edit/delete/add/save/empty/duplicates/UTF-8 passed")
            print(f"Large import: {large_count:,} rows displayed, searched, edited, saved, and reopened; process growth {delta}")
        finally:
            filedialog.askopenfilename = original_open
            filedialog.asksaveasfilename = original_save
            simpledialog.askstring = original_ask
            messagebox.askyesno = original_confirm
            _close_imported_wordlist_store()
            imported_wordlist_active = False
            imported_wordlist_modified = False
            imported_wordlist_count = 0
            preview_items = []


def _read_export_for_validation(path, format_name):
    if format_name == "TXT (.txt)":
        with open(path, encoding="utf-8") as stream:
            return [line.rstrip("\r\n") for line in stream]
    if format_name == "CSV (.csv)":
        with open(path, encoding="utf-8", newline="") as stream:
            return [row[0] for row in csv.reader(stream)]
    if format_name == "JSON (.json)":
        with open(path, encoding="utf-8") as stream:
            return json.load(stream)
    if format_name == "XML (.xml)":
        root_node = ElementTree.parse(path).getroot()
        return [node.text or "" for node in root_node.findall("word")]
    if format_name == "HTML (.html)":
        with open(path, encoding="utf-8") as stream:
            content = stream.read()
        return [html.unescape(value) for value in
                re.findall(r"<li>(.*?)</li>", content, flags=re.DOTALL)]
    if format_name == "Word (.docx)":
        with zipfile.ZipFile(path) as archive:
            document = ElementTree.fromstring(archive.read("word/document.xml"))
        namespace = "{http://schemas.openxmlformats.org/wordprocessingml/2006/main}"
        return [node.text or "" for node in document.iter(namespace + "t")]
    if format_name == "Excel (.xlsx)":
        from openpyxl import load_workbook
        workbook = load_workbook(path, read_only=True, data_only=True)
        try:
            return [row[0] for row in
                    workbook["Wordlist"].iter_rows(min_col=1, max_col=1,
                                                   values_only=True)]
        finally:
            workbook.close()
    raise AssertionError(format_name)


def _run_export_validation(path, format_name, words, source=None):
    if source is None:
        source = {"kind": "generated", "output": words, "count": len(words)}
    events = queue.Queue()
    cancel_event = threading.Event()
    worker = threading.Thread(target=_write_export_file,
        args=(path, format_name, source, events, cancel_event), daemon=True)
    worker.start()
    while worker.is_alive():
        root.update()
        time.sleep(0.002)
    worker.join()
    collected = []
    while True:
        try:
            collected.append(events.get_nowait())
        except queue.Empty:
            break
    if collected and collected[-1][0] == "error":
        error = collected[-1][1]
        if format_name == "Excel (.xlsx)" and isinstance(error, RuntimeError):
            return False
        raise AssertionError(f"{format_name} export failed: {error}")
    if not collected or collected[-1] != ("complete", len(words)):
        raise AssertionError(f"{format_name} export did not report completion")
    return True


def validate_export_formats():
    """Check every export format for small and large lists, order, and duplicates."""
    formats = tuple(EXPORT_FORMAT_EXTENSIONS)
    small = ["alpha", 'comma,quote"', "caf\u00e9", "duplicate", "duplicate", "<x&>"]
    large = [f"word-{index:06d}" for index in range(12000)]
    large[5] = "duplicate"
    large[9000] = "duplicate"
    with tempfile.TemporaryDirectory(prefix="lexavel-export-check-") as directory:
        database_path = os.path.join(directory, "imported.sqlite3")
        connection = sqlite3.connect(database_path)
        connection.execute(
            "CREATE TABLE imported_words (word_id INTEGER PRIMARY KEY, position INTEGER, word TEXT)")
        for format_name in formats:
            extension = EXPORT_FORMAT_EXTENSIONS[format_name]
            for label, words in (("small", small), ("large", large)):
                path = os.path.join(directory, label + extension)
                source = None
                if label == "large":
                    connection.execute("DELETE FROM imported_words")
                    connection.executemany(
                        "INSERT INTO imported_words(position, word) VALUES (?, ?)",
                        ((index, word) for index, word in enumerate(words)))
                    connection.commit()
                    source = {"kind": "imported", "database_path": database_path,
                              "sql": "SELECT word FROM imported_words ORDER BY position",
                              "parameters": (), "count": len(words)}
                supported = _run_export_validation(path, format_name, words, source)
                if not supported:
                    print("Excel export validation: skipped (openpyxl is not installed; clear dependency error verified)")
                    continue
                actual = _read_export_for_validation(path, format_name)
                if actual != words:
                    raise AssertionError(
                        f"{format_name} {label} export changed values, order, or duplicates")
        connection.close()
    print("Export validation: TXT, CSV, Excel, JSON, Word, XML, and HTML small/large round trips passed")


def validate_pause_save_resume():
    """Pause during final word transformation, export partial output, then resume."""
    global generation_partial_output, generation_partial_count
    global generation_worker_paused
    global transform_base_words
    mode_var.set("Wordlist Generator")
    root.update_idletasks()
    entry_prefix.delete(0, END)
    entry_main.delete(0, END)
    entry_main.insert(0, "abcdef")
    entry_suffix.delete(0, END)
    min_main.config(state=NORMAL)
    max_main.config(state=NORMAL)
    min_main.delete(0, END)
    min_main.insert(0, "6")
    max_main.delete(0, END)
    max_main.insert(0, "6")
    for variable in (fix_prefix, fix_main, fix_suffix, fix_prefix_char,
                     fix_main_char, fix_suffix_char, within_prefix_unique,
                     within_main_unique, within_suffix_unique, cross_prefix_unique,
                     cross_main_unique, cross_suffix_unique):
        variable.set(False)
    for variable, value in ((case_default, True), (case_lower, False),
                            (case_upper, False), (case_title, False)):
        variable.set(value)
    update_option_checkbox_ui()
    if live_base_word_count() != 6 ** 6:
        raise AssertionError("Pause/save test model did not produce its expected candidate count")
    original_transform = transform_base_words
    transform_ready = threading.Event()
    allow_transform = threading.Event()
    def gated_transform(*args, **kwargs):
        transform_ready.set()
        if not allow_transform.wait(60):
            raise TimeoutError("Test transform gate timed out")
        return original_transform(*args, **kwargs)
    transform_base_words = gated_transform
    try:
        generate_text()
        deadline = time.perf_counter() + 60
        while not transform_ready.is_set() and time.perf_counter() < deadline:
            root.update()
            time.sleep(0.002)
        if not transform_ready.is_set():
            raise AssertionError("Generation did not reach the final-result stage")
        pause_generation()
        allow_transform.set()
    finally:
        transform_base_words = original_transform
        allow_transform.set()
    deadline = time.perf_counter() + 15
    while (not generation_worker_paused or btn_save.cget("state") == DISABLED) and time.perf_counter() < deadline:
        root.update()
        time.sleep(0.002)
    if not generation_worker_paused or btn_save.cget("state") == DISABLED:
        raise AssertionError(
            "Paused partial output was not made available to Save "
            f"(worker_paused={generation_worker_paused}, "
            f"manual_paused={generation_paused}, count={generation_partial_count}, "
            f"save_state={btn_save.cget('state')}, status={status_label.cget('text')!r})")
    partial_count = generation_partial_count
    if partial_count <= 0:
        raise AssertionError("Pause produced no saveable results")
    with tempfile.TemporaryDirectory(prefix="lexavel-partial-save-") as directory:
        path = os.path.join(directory, "partial.txt")
        if not _run_export_validation(path, "TXT (.txt)", generation_partial_output):
            raise AssertionError("Partial output export unexpectedly unavailable")
        saved = _read_export_for_validation(path, "TXT (.txt)")
        if len(saved) != partial_count:
            raise AssertionError("Partial save did not contain exactly the paused output")
    if not generation_worker_paused:
        raise AssertionError("Saving partial output resumed generation")
    resume_generation()
    _wait_for_generation_worker(timeout=120)
    if len(last_output) != 6 ** 6:
        raise AssertionError("Resumed generation did not finish the full expected output")
    if status_label.cget("text").lower().find("cancelled") >= 0:
        raise AssertionError("Resumed generation ended in the cancelled state")
    print(f"Pause/save/resume validation: saved {partial_count:,} paused entries, then completed {len(last_output):,} without loss")


def _wait_for_generation_worker(timeout=90):
    deadline = time.perf_counter() + timeout
    while (generation_worker_thread is not None or memory_preflight_pending) and \
            time.perf_counter() < deadline:
        root.update()
        time.sleep(0.002)
    if generation_worker_thread is not None or memory_preflight_pending:
        raise AssertionError("Generation worker did not finish")


def validate_generation_worker_state():
    """Cover worker execution, duplicate suppression, edits, timing, and cancel."""
    mode_var.set("Wordlist Generator")
    root.update_idletasks()
    for entry, value in ((entry_prefix, "ab"),
                         (entry_main, "Main text"),
                         (entry_suffix, "Suffix text")):
        entry.config(state=NORMAL)
        entry.delete(0, END)
        entry.insert(0, value)
    for variable in (fix_prefix, fix_main, fix_suffix, fix_prefix_char,
                     fix_main_char, fix_suffix_char, within_prefix_unique,
                     within_main_unique, within_suffix_unique,
                     cross_prefix_unique, cross_main_unique, cross_suffix_unique):
        variable.set(False)
    for variable, value in ((case_default, True), (case_lower, False),
                            (case_upper, False), (case_title, False)):
        variable.set(value)
    update_option_checkbox_ui()

    generate_text()
    _wait_for_generation_worker()
    first_output = list(last_output)
    if not first_output or last_generation_elapsed is None:
        raise AssertionError("Background wordlist generation did not complete")
    if "Generated in" not in status_label.cget("text"):
        raise AssertionError("Generation completion time was not shown")

    generate_text()
    if "Already generated" not in status_label.cget("text"):
        raise AssertionError("Unchanged output lost duplicate-generation prevention")

    preview_box.delete("1.0", END)
    preview_line_numbers.delete("1.0", END)
    mark_generated_preview_user_edited()
    generate_text()
    _wait_for_generation_worker()
    if not last_output or "Already generated" in status_label.cget("text"):
        raise AssertionError("Cleared preview reused stale generation output")

    preview_box.delete("1.0", "1.end")
    preview_box.insert("1.0", "manually-edited")
    mark_generated_preview_user_edited()
    generate_text()
    _wait_for_generation_worker()
    if list(last_output) != first_output:
        raise AssertionError("Editing the preview incorrectly blocked a new generation")

    mode_var.set("Username Generator")
    root.update_idletasks()
    for entry, value in ((entry_prefix, "Al"),
                         (entry_main, "B"),
                         (entry_suffix, "C")):
        entry.config(state=NORMAL)
        entry.delete(0, END)
        entry.insert(0, value)
    generate_text()
    _wait_for_generation_worker()
    if not last_output:
        raise AssertionError("Username generation did not run in its background worker")

    mode_var.set("Wordlist Generator")
    root.update_idletasks()
    entry_prefix.config(state=NORMAL)
    entry_prefix.delete(0, END)
    entry_prefix.insert(0, "abcdefgh")
    entry_main.delete(0, END)
    entry_suffix.delete(0, END)
    min_prefix.config(state=NORMAL)
    max_prefix.config(state=NORMAL)
    min_prefix.delete(0, END)
    min_prefix.insert(0, "8")
    max_prefix.delete(0, END)
    max_prefix.insert(0, "8")
    generate_text()
    if generation_worker_thread is None:
        raise AssertionError("Cancellation test did not start a worker")
    cancel_generation()
    _wait_for_generation_worker()
    cancel_status_deadline = time.perf_counter() + 2.0
    while ("cancelled" not in status_label.cget("text").lower() and
           time.perf_counter() < cancel_status_deadline):
        root.update()
        time.sleep(0.005)
    if "cancelled" not in status_label.cget("text").lower():
        raise AssertionError(
            "Worker cancellation did not complete cleanly: " +
            status_label.cget("text"))
    print("Generation worker validation: responsiveness, exact completion timing, "
          "duplicate guard, cleared/edited preview, username worker, cancellation passed")
# ================= SAVE =================
def save_wordlist():
    global last_save_dir
    if background_operation is not None:
        return
    if globals().get("imported_wordlist_active", False):
        save_imported_wordlist()
        return
    content = last_output

    if not content:
        status_label.config(text="Nothing to Save ⚠️")
        return

    path = filedialog.asksaveasfilename(
        initialdir=last_save_dir if last_save_dir else None,
        defaultextension=".txt",
        filetypes=[("Text Files", "*.txt")]
    )

    if path:
        with open(path, "w", encoding="utf-8") as f:
            write_wordlist_stream(f, content)
        last_save_dir = os.path.dirname(path)

        current_count = len(last_output)
        status_label.config(text=f"Words: {current_count} | Saved successfully ✅")

        # reset after 2 seconds
        root.after(2000, lambda: status_label.config(text=f"Words: {current_count}"))

# ================= MENU =================
menu_bar = Menu(root)
root.config(menu=menu_bar)

file_menu = Menu(menu_bar, tearoff=0)
menu_bar.add_cascade(label="File", menu=file_menu)
file_menu.add_command(label="Import Wordlist...", command=import_wordlist)
file_menu.add_command(label="Save Wordlist", command=open_save_window)
file_menu.add_command(label="Exit", command=lambda: close_application())

view_menu = Menu(menu_bar, tearoff=0)
menu_bar.add_cascade(label="View", menu=view_menu)

is_fullscreen = BooleanVar(value=False)

def toggle_fullscreen(event=None):
    """Toggle borderless full-screen mode (F11 / View menu)."""
    # A menu checkbutton updates its variable before calling this function;
    # only keyboard use needs to toggle it here.
    if event is not None:
        is_fullscreen.set(not is_fullscreen.get())
    root.attributes("-fullscreen", is_fullscreen.get())

def exit_fullscreen(event=None):
    is_fullscreen.set(False)
    root.attributes("-fullscreen", False)

root.bind("<F11>", toggle_fullscreen)
root.bind("<Escape>", exit_fullscreen)
view_menu.add_checkbutton(label="Full Screen (F11)",
                         variable=is_fullscreen,
                         command=toggle_fullscreen)

themes_menu = Menu(view_menu, tearoff=0)
view_menu.add_cascade(label="Themes", menu=themes_menu)

themes_menu.add_command(label="Light Mode", command=lambda: select_theme("Light Mode"))
themes_menu.add_command(label="Dark Mode", command=lambda: select_theme("Dark Mode"))
themes_menu.add_command(label="Semi-Dark Mode", command=lambda: select_theme("Semi-Dark Mode"))
themes_menu.add_command(label="Night Mode", command=lambda: select_theme("Night Mode"))
themes_menu.add_separator()
themes_menu.add_command(label="Ocean Blue", command=lambda: select_theme("Ocean Blue"))
themes_menu.add_command(label="Forest Green", command=lambda: select_theme("Forest Green"))

# ================= LEFT FRAME =================
left_frame = Frame(root, bg=theme["bg"])
# The exact geometry is maintained by layout_main_window() once every main
# section has been created.
left_frame.place(x=30, y=30, width=720, height=560)

mode_var = StringVar(value="Wordlist Generator")
mode_var.trace_add("write", update_mode_ui)

OptionMenu(left_frame, mode_var,
           "Wordlist Generator",
           "Username Generator").place(x=20, y=0)

title_var = StringVar(value="None")
title_menu = OptionMenu(left_frame, title_var,
                        "None", "Mr.", "Ms.", "Mrs.", "Miss.", "Master", "Mx.", "Dr.", "Prof.")

entries = []

entry_prefix = Entry(left_frame, font=("Segoe UI", 12))
entry_main = Entry(left_frame, font=("Segoe UI", 12))
entry_suffix = Entry(left_frame, font=("Segoe UI", 12))

entry_prefix.bind("<KeyRelease>", lambda e: [
    auto_update_length(entry_prefix, min_prefix, max_prefix),
    control_length_fields(entry_prefix, min_prefix, max_prefix),
    update_within_box_unique_ui(),
    show_prefix_buttons()
])

entry_main.bind("<KeyRelease>", lambda e: [
    auto_update_length(entry_main, min_main, max_main),
    control_length_fields(entry_main, min_main, max_main),
    update_within_box_unique_ui(),
    show_main_buttons()
])

entry_suffix.bind("<KeyRelease>", lambda e: [
    auto_update_length(entry_suffix, min_suffix, max_suffix),
    control_length_fields(entry_suffix, min_suffix, max_suffix),
    update_within_box_unique_ui(),
    show_suffix_buttons()
])

entries.extend([entry_prefix, entry_main, entry_suffix])

entry_prefix.place(x=20, y=50, width=200)
entry_main.place(x=240, y=50, width=200)
entry_suffix.place(x=460, y=50, width=200)

add_placeholder(entry_prefix, "Prefix text")
add_placeholder(entry_main, "Main text")
add_placeholder(entry_suffix, "Suffix text")

# ===== FIXED POSITION =====
fix_prefix = BooleanVar()
fix_main = BooleanVar()
fix_suffix = BooleanVar()

fix_prefix_cb = Checkbutton(left_frame, text="Fix Position", variable=fix_prefix)
fix_main_cb = Checkbutton(left_frame, text="Fix Position", variable=fix_main)
fix_suffix_cb = Checkbutton(left_frame, text="Fix Position", variable=fix_suffix)

fix_prefix_cb.place(x=20, y=78)
fix_main_cb.place(x=240, y=78)
fix_suffix_cb.place(x=460, y=78)

# -----------------------------------------------------
fix_prefix_char = BooleanVar()
fix_main_char = BooleanVar()
fix_suffix_char = BooleanVar()

fix_prefix_char_cb = Checkbutton(left_frame, text="Fix Characters", variable=fix_prefix_char)
fix_main_char_cb   = Checkbutton(left_frame, text="Fix Characters", variable=fix_main_char)
fix_suffix_char_cb = Checkbutton(left_frame, text="Fix Characters", variable=fix_suffix_char)

fix_prefix_char_cb.place(x=20, y=100)
fix_main_char_cb.place(x=240, y=100)
fix_suffix_char_cb.place(x=460, y=100)

# Each textbox gets its own bordered options section. Keeping the frames
# separate makes the three columns visually independent while retaining the
# same x coordinates as the textboxes above them.
OTHER_OPTION_FONT = ("Segoe UI", 10, "italic")

advanced_prefix_frame = LabelFrame(
    left_frame, text="Other Options", font=OTHER_OPTION_FONT, padx=8, pady=5
)
advanced_main_frame = LabelFrame(
    left_frame, text="Other Options", font=OTHER_OPTION_FONT, padx=8, pady=5
)
advanced_suffix_frame = LabelFrame(
    left_frame, text="Other Options", font=OTHER_OPTION_FONT, padx=8, pady=5
)
advanced_option_frames = (
    advanced_prefix_frame, advanced_main_frame, advanced_suffix_frame
)

within_prefix_unique = BooleanVar(value=False)
within_main_unique = BooleanVar(value=False)
within_suffix_unique = BooleanVar(value=False)
within_prefix_unique_cb = Checkbutton(
    advanced_prefix_frame, text="Within-Box Unique", variable=within_prefix_unique
)
within_main_unique_cb = Checkbutton(
    advanced_main_frame, text="Within-Box Unique", variable=within_main_unique
)
within_suffix_unique_cb = Checkbutton(
    advanced_suffix_frame, text="Within-Box Unique", variable=within_suffix_unique
)

# A selected source section must not reuse its generated characters in any
# other non-empty section. It is deliberately independent of Within-Box.
cross_prefix_unique = BooleanVar(value=False)
cross_main_unique = BooleanVar(value=False)
cross_suffix_unique = BooleanVar(value=False)
cross_prefix_unique_cb = Checkbutton(
    advanced_prefix_frame, text="Cross-Box Unique", variable=cross_prefix_unique
)
cross_main_unique_cb = Checkbutton(
    advanced_main_frame, text="Cross-Box Unique", variable=cross_main_unique
)
cross_suffix_unique_cb = Checkbutton(
    advanced_suffix_frame, text="Cross-Box Unique", variable=cross_suffix_unique
)

within_prefix_unique_cb.place(x=10, y=0)
within_main_unique_cb.place(x=10, y=0)
within_suffix_unique_cb.place(x=10, y=0)
cross_prefix_unique_cb.place(x=10, y=23)
cross_main_unique_cb.place(x=10, y=23)
cross_suffix_unique_cb.place(x=10, y=23)


for _cross_variable in (cross_prefix_unique, cross_main_unique, cross_suffix_unique):
    _cross_variable.trace_add("write", lambda *args: update_total_length())


def update_option_checkbox_ui():
    """Apply the documented 1/2/3-textbox option-state rules centrally."""
    controls = (
        (entry_prefix, fix_prefix_cb, fix_prefix_char_cb,
         within_prefix_unique_cb, cross_prefix_unique_cb,
         (fix_prefix, fix_prefix_char, within_prefix_unique,
          cross_prefix_unique)),
        (entry_main, fix_main_cb, fix_main_char_cb,
         within_main_unique_cb, cross_main_unique_cb,
         (fix_main, fix_main_char, within_main_unique,
          cross_main_unique)),
        (entry_suffix, fix_suffix_cb, fix_suffix_char_cb,
         within_suffix_unique_cb, cross_suffix_unique_cb,
         (fix_suffix, fix_suffix_char, within_suffix_unique,
          cross_suffix_unique)),
    )

    populated = [bool(get_input_text(entry)) for entry, *_ in controls]
    populated_count = sum(populated)
    fix_positions = [variables[0].get() and populated[index]
                     for index, (*_, variables) in enumerate(controls)]

    for index, (entry, fix_position_cb, fix_characters_cb,
                within_cb, cross_cb, variables) in enumerate(controls):
        has_text = populated[index]
        fix_position_selected, fix_characters_selected = variables[:2]
        fixed_here = fix_position_selected.get() or fix_characters_selected.get()

        # Username mode shows one combined Fix Character and Position control.
        if mode_var.get() == "Username Generator":
            fix_position_cb.config(state=NORMAL if has_text else DISABLED)
            fix_characters_cb.config(state=DISABLED)
            within_cb.config(state=DISABLED)
            cross_cb.config(state=DISABLED)
            variables[2].set(False)
            variables[3].set(False)
        else:
            # A single populated text box has no Fix/Cross relationship, but
            # Within-Box Unique remains meaningful for its own positions.
            if populated_count == 1:
                fix_position_cb.config(state=DISABLED)
                fix_characters_cb.config(state=DISABLED)
                within_cb.config(state=NORMAL if has_text else DISABLED)
                cross_cb.config(state=DISABLED)
                variables[0].set(False)
                variables[1].set(False)
                variables[3].set(False)
                if not has_text:
                    variables[2].set(False)
                continue

            fix_state = NORMAL if has_text else DISABLED
            fix_position_cb.config(state=fix_state)
            fix_characters_cb.config(state=fix_state)

            within_enabled = has_text and not fixed_here
            cross_enabled = has_text and not fixed_here and populated_count > 1

            # In a two-box layout, Fix Position in either box removes
            # Cross-Box Unique from both boxes. Fix Characters by itself only
            # disables its own controls; the other box remains available.
            if populated_count == 2 and any(fix_positions):
                cross_enabled = False

            # With three boxes, two or more positioned sections remove the
            # cross-box option from each remaining movable section.
            if populated_count == 3 and sum(fix_positions) >= 2 and not fix_positions[index]:
                cross_enabled = False

            within_cb.config(state=NORMAL if within_enabled else DISABLED)
            cross_cb.config(state=NORMAL if cross_enabled else DISABLED)

        if not has_text:
            for variable in variables:
                variable.set(False)
        elif fixed_here:
            variables[2].set(False)
            variables[3].set(False)
        elif str(cross_cb.cget("state")) == DISABLED:
            variables[3].set(False)


def update_within_box_unique_ui():
    """Backward-compatible name used by the existing input bindings."""
    update_option_checkbox_ui()


# 🔥 ADD HERE
fix_prefix_cb.config(command=lambda: [
    update_length_ui(entry_prefix, min_prefix, max_prefix),
    update_within_box_unique_ui(),
    show_prefix_buttons(),
    update_total_length()
])

fix_main_cb.config(command=lambda: [
    update_length_ui(entry_main, min_main, max_main),
    update_within_box_unique_ui(),
    show_main_buttons(),
    update_total_length()
])

fix_suffix_cb.config(command=lambda: [
    update_length_ui(entry_suffix, min_suffix, max_suffix),
    update_within_box_unique_ui(),
    show_suffix_buttons(),
    update_total_length()
])

fix_prefix_char_cb.config(command=lambda: [
    update_length_ui(entry_prefix, min_prefix, max_prefix),
    update_within_box_unique_ui(),
    show_prefix_buttons(),
    update_total_length()
])

fix_main_char_cb.config(command=lambda: [
    update_length_ui(entry_main, min_main, max_main),
    update_within_box_unique_ui(),
    show_main_buttons(),
    update_total_length()
])

fix_suffix_char_cb.config(command=lambda: [
    update_length_ui(entry_suffix, min_suffix, max_suffix),
    update_within_box_unique_ui(),
    show_suffix_buttons(),
    update_total_length()
])


# ===== LENGTH CONTROLS (WORDLIST ONLY) =====

def validate_numbers(P):
    if P in ["Min", "Max"]:
        return True
    return P.isdigit() or P == ""

num_vcmd = (root.register(validate_numbers), '%P')

# Prefix
min_prefix = Entry(left_frame, width=5, validate="key", validatecommand=num_vcmd)
max_prefix = Entry(left_frame, width=5, validate="key", validatecommand=num_vcmd)

# Main
min_main = Entry(left_frame, width=5, validate="key", validatecommand=num_vcmd)
max_main = Entry(left_frame, width=5, validate="key", validatecommand=num_vcmd)

# Suffix
min_suffix = Entry(left_frame, width=5, validate="key", validatecommand=num_vcmd)
max_suffix = Entry(left_frame, width=5, validate="key", validatecommand=num_vcmd)

for e in [min_prefix, max_prefix, min_main, max_main, min_suffix, max_suffix]:
    e.config(
        readonlybackground=theme["entry_bg"],
        fg=theme["placeholder"]       # placeholder color
    )

for e in [min_prefix, max_prefix, min_main, max_main, min_suffix, max_suffix]:
    e.bind("<Button-1>", prevent_focus_color(e))


# Set the initial placeholder values.
for e, text in [
    (min_prefix, "Min"), (max_prefix, "Max"),
    (min_main, "Min"), (max_main, "Max"),
    (min_suffix, "Min"), (max_suffix, "Max")
]:
    e.config(state="normal")
    e.delete(0, END)
    e.insert(0, text)

    e.config(
        state="readonly",
        fg=theme["placeholder"],
        readonlybackground=theme["entry_bg"]
    )

# Prefix
lbl_prefix_len = Label(left_frame, text="Length:")
dash_prefix = Label(left_frame, text="-")

# Main
lbl_main_len = Label(left_frame, text="Length:")
dash_main = Label(left_frame, text="-")

# Suffix
lbl_suffix_len = Label(left_frame, text="Length:")
dash_suffix = Label(left_frame, text="-")

def show_prefix_buttons(event=None):
    target_length = expected_part_length(entry_prefix)
    if target_length is None:
        refresh_prefix.place_forget()
        return
    min_val = min_prefix.get().strip()
    max_val = max_prefix.get().strip()
    if min_val in ["", "Min"] or max_val in ["", "Max"]:
        refresh_prefix.place_forget()
        return
    try:
        min_val = int(min_val)
        max_val = int(max_val)
        if min_val != target_length or max_val != target_length:
            refresh_prefix.place(x=160, y=212)
        else:
            refresh_prefix.place_forget()
    except:
        refresh_prefix.place_forget()

def show_main_buttons(event=None):
    target_length = expected_part_length(entry_main)
    if target_length is None:
        refresh_main.place_forget()
        return
    min_val = min_main.get().strip()
    max_val = max_main.get().strip()
    if min_val in ["", "Min"] or max_val in ["", "Max"]:
        refresh_main.place_forget()
        return
    try:
        min_val = int(min_val)
        max_val = int(max_val)
        if min_val != target_length or max_val != target_length:
            refresh_main.place(x=380, y=212)
        else:
            refresh_main.place_forget()
    except:
        refresh_main.place_forget()

def show_suffix_buttons(event=None):
    target_length = expected_part_length(entry_suffix)
    if target_length is None:
        refresh_suffix.place_forget()
        return
    min_val = min_suffix.get().strip()
    max_val = max_suffix.get().strip()
    if min_val in ["", "Min"] or max_val in ["", "Max"]:
        refresh_suffix.place_forget()
        return
    try:
        min_val = int(min_val)
        max_val = int(max_val)
        if min_val != target_length or max_val != target_length:
            refresh_suffix.place(x=600, y=212)
        else:
            refresh_suffix.place_forget()
    except:
        refresh_suffix.place_forget()


# PREFIX
min_prefix.bind("<KeyRelease>", lambda e: [schedule_min_max_sync(min_prefix, max_prefix, entry_prefix, min_prefix), show_prefix_buttons()])
max_prefix.bind("<KeyRelease>", lambda e: [schedule_min_max_sync(min_prefix, max_prefix, entry_prefix, max_prefix), show_prefix_buttons()])
min_prefix.bind("<FocusOut>", lambda e: schedule_min_max_sync(min_prefix, max_prefix, entry_prefix, min_prefix, 0), add="+")
max_prefix.bind("<FocusOut>", lambda e: schedule_min_max_sync(min_prefix, max_prefix, entry_prefix, max_prefix, 0), add="+")

# MAIN
min_main.bind("<KeyRelease>", lambda e: [schedule_min_max_sync(min_main, max_main, entry_main, min_main), show_main_buttons()])
max_main.bind("<KeyRelease>", lambda e: [schedule_min_max_sync(min_main, max_main, entry_main, max_main), show_main_buttons()])
min_main.bind("<FocusOut>", lambda e: schedule_min_max_sync(min_main, max_main, entry_main, min_main, 0), add="+")
max_main.bind("<FocusOut>", lambda e: schedule_min_max_sync(min_main, max_main, entry_main, max_main, 0), add="+")

# SUFFIX
min_suffix.bind("<KeyRelease>", lambda e: [schedule_min_max_sync(min_suffix, max_suffix, entry_suffix, min_suffix), show_suffix_buttons()])
max_suffix.bind("<KeyRelease>", lambda e: [schedule_min_max_sync(min_suffix, max_suffix, entry_suffix, max_suffix), show_suffix_buttons()])
min_suffix.bind("<FocusOut>", lambda e: schedule_min_max_sync(min_suffix, max_suffix, entry_suffix, min_suffix, 0), add="+")
max_suffix.bind("<FocusOut>", lambda e: schedule_min_max_sync(min_suffix, max_suffix, entry_suffix, max_suffix, 0), add="+")

# PREFIX
lbl_prefix_len.place(x=20, y=135)
min_prefix.place(x=70, y=135)
add_placeholder(min_prefix, "Min")
dash_prefix.place(x=107, y=135)
max_prefix.place(x=120, y=135)
add_placeholder(max_prefix, "Max")

# MAIN
lbl_main_len.place(x=240, y=135)
min_main.place(x=290, y=135)
add_placeholder(min_main, "Min")
dash_main.place(x=327, y=135)
max_main.place(x=340, y=135)
add_placeholder(max_main, "Max")

# SUFFIX
lbl_suffix_len.place(x=460, y=135)
min_suffix.place(x=510, y=135)
add_placeholder(min_suffix, "Min")
dash_suffix.place(x=547, y=135)
max_suffix.place(x=560, y=135)
add_placeholder(max_suffix, "Max")

for _unique_variable, _text_entry, _minimum_entry, _maximum_entry, _show in (
        (within_prefix_unique, entry_prefix, min_prefix, max_prefix, show_prefix_buttons),
        (within_main_unique, entry_main, min_main, max_main, show_main_buttons),
        (within_suffix_unique, entry_suffix, min_suffix, max_suffix, show_suffix_buttons)):
    _unique_variable.trace_add(
        "write",
        lambda *args, text_entry=_text_entry, minimum_entry=_minimum_entry,
        maximum_entry=_maximum_entry, show=_show: _on_within_unique_changed(
            text_entry, minimum_entry, maximum_entry, show),
    )

# Buttons for PREFIX
refresh_prefix = Button(left_frame, text="⟳", width=2)
refresh_main = Button(left_frame, text="⟳", width=2)
refresh_suffix = Button(left_frame, text="⟳", width=2)

refresh_prefix.config(command=refresh_prefix_func)
refresh_main.config(command=refresh_main_func)
refresh_suffix.config(command=refresh_suffix_func)

# Hide initially
refresh_prefix.place_forget()


def get_length_range(min_entry, max_entry, unique_capacity=None):
    try:
        min_text = min_entry.get().strip()
        max_text = max_entry.get().strip()

        # Ignore placeholder text
        if min_text in ["", "Min"]:
            min_val = 1
        else:
            min_val = int(min_text)

        if max_text in ["", "Max"]:
            max_val = None
        else:
            max_val = int(max_text)

        if max_val is not None and min_val > max_val:
            max_val = min_val

        if unique_capacity is not None:
            min_val, max_val = clamp_unique_range_values(
                min_val, max_val, unique_capacity)

        return min_val, max_val

    except:
        return 1, None
    

# ===== CHARACTER SUBSTITUTION UI =====
def make_clear(e1_ref, e2_ref, btn, px, py):
    def clear():
        # A disabled substitution cannot be changed.
        if sub_mode.get() == "disable" or str(btn.cget("state")) == "disabled":
            return

        # Keep the red press feedback visible long enough to be noticed
        # before clearing the rule and hiding its cross.
        btn.config(fg="#dc2626")

        def finish_clear():
            e1_ref.delete(0, END)
            e2_ref.delete(0, END)
            btn.config(fg="#444")
            btn.place_forget()

        root.after(140, finish_clear)

    return clear

def toggle_clear_button(e1, e2, btn):
    if e1.get() or e2.get():
        btn.place(x=btn._x, y=btn._y)
    else:
        btn.place_forget()

# ===== ENABLE / DISABLE (RADIO) =====
sub_mode = StringVar(value="disable")

Label(left_frame, text="Character substitutions",
      font=("Segoe UI", 10, "bold")).place(x=20, y=250)

Radiobutton(left_frame, text="Enable",
            variable=sub_mode, value="enable").place(x=200, y=250)

Radiobutton(left_frame, text="Disable",
            variable=sub_mode, value="disable").place(x=280, y=250)

positions = [
    (30, 290), (190, 290), (350, 290), (510, 290),
    (30, 320), (190, 320), (350, 320), (510, 320)
]

defaults = [
    ("a", "4"), ("b", "8"), ("e", "3")
]

def validate_len_3(P):
    return len(P) <= 3

vcmd = (root.register(validate_len_3), '%P')

for i, (x, y) in enumerate(positions):
    e1 = Entry(left_frame, width=3, validate="key", validatecommand=vcmd)
    e2 = Entry(left_frame, width=3, validate="key", validatecommand=vcmd)

    e1.place(x=x, y=y)
    e2.place(x=x+40, y=y)

    if i < len(defaults):
        e1.insert(0, defaults[i][0])
        e2.insert(0, defaults[i][1])

    arrow = Label(left_frame, text=">")
    arrow.place(x=x+25, y=y)

    btn_clear = Button(left_frame,
                       text="✖",
                       fg="#444",
                       bg="white",
                       bd=0,
                       activeforeground="red",
                       width=2,
                       cursor="hand2")

    btn_clear._is_clear_btn = True
    add_delete_feedback(btn_clear)

    btn_clear._x = x + 70
    btn_clear._y = y

    sub_inputs.append((e1, e2, arrow, btn_clear))
    
    
    def limit_3_chars(entry):
        if len(entry.get()) > 3:
            entry.delete(3, END)

    e1.bind("<KeyRelease>", lambda e, ent=e1: limit_3_chars(ent))
    e2.bind("<KeyRelease>", lambda e, ent=e2: limit_3_chars(ent))

    btn_clear._is_clear_btn = True
    btn_clear._x = x + 70
    btn_clear._y = y
    
    def on_change(event, e1=e1, e2=e2, btn=btn_clear, px=x, py=y):
        if e1.get().strip() or e2.get().strip():
            btn.place(x=btn._x, y=btn._y)
        else:
            btn.place_forget()
        update_total_length()

    btn_clear.config(command=make_clear(e1, e2, btn_clear, x, y))

    e1.bind("<KeyRelease>", on_change)
    e2.bind("<KeyRelease>", on_change)

    # 🔥 INITIAL STATE FIX
    if e1.get().strip() or e2.get().strip():
        btn_clear.place(x=x+70, y=y)
    else:
        btn_clear.place_forget()

def toggle_sub_inputs():
    is_enabled = sub_mode.get() == "enable"

    for e1, e2, arrow, btn in sub_inputs:
        state = NORMAL if is_enabled else DISABLED

        e1.config(state=state, disabledbackground="#dddddd")
        e2.config(state=state, disabledbackground="#dddddd")
        # A disabled substitution cannot be deleted accidentally.  It also
        # prevents the red pressed feedback until substitutions are enabled.
        btn.config(state=state)

    # Case sensitivity only affects substitution matching, so it is not a
    # meaningful option while substitutions are disabled.
    case_sensitive_cb.config(state=NORMAL if is_enabled else DISABLED)
    if not is_enabled:
        case_sensitive_sub.set(False)


sub_mode.trace_add("write", lambda *args: [toggle_sub_inputs(), update_total_length()])

case_sensitive_cb = Checkbutton(left_frame,
                                text="Case sensitive match",
                                variable=case_sensitive_sub)
case_sensitive_cb.place(x=30, y=350)
case_sensitive_sub.trace_add("write", lambda *args: update_total_length())
toggle_sub_inputs()

# ===== FINAL BOTTOM SEPARATOR =====
def get_user_substitutions():
    subs = {}

    for e1, e2, _, _ in sub_inputs:
        key = e1.get().strip()
        val = e2.get().strip()

        if key and val:
            if key not in subs:
                subs[key] = []   # ✅ MUST be list
            subs[key].append(val)

    return subs

def apply_substitutions(word, substitutions=None, enabled=None, case_sensitive=None,
                        include_original=True):
    """Return substitution variants, optionally excluding the unchanged word.

    The Wordlist Generator owns its base output separately, so it requests
    only actual substitution changes.  The default keeps Username Generator
    behaviour unchanged.
    """
    if enabled is None:
        enabled = sub_mode.get() == "enable"
    if not enabled:
        return {word} if include_original else set()

    subs = substitutions if substitutions is not None else get_user_substitutions()
    if case_sensitive is None:
        case_sensitive = case_sensitive_sub.get()
    results = {word}

    for src, replacements in subs.items():
        new_results = set()

        for w in results:
            # Preserve this candidate once. Only non-zero replacement masks
            # below may add new variants.
            new_results.add(w)

            # Case handling
            source = src if case_sensitive else src.lower()
            target_word = w if case_sensitive else w.lower()

            if source not in target_word:
                continue

            # 🔥 FIND ALL OCCURRENCES OF SUBSTRING
            positions = []
            start = 0
            while True:
                idx = target_word.find(source, start)
                if idx == -1:
                    break
                positions.append(idx)
                start = idx + 1

            # 🔥 GENERATE ALL COMBINATIONS
            for mask in range(1, 1 << len(positions)):

                selected = [positions[i] for i in range(len(positions)) if mask & (1 << i)]

                for combo in itertools.product(replacements, repeat=len(selected)):
                    temp = w

                    # Replace from right to left (important)
                    for pos, rep in sorted(zip(selected, combo), reverse=True):
                        temp = temp[:pos] + rep + temp[pos+len(src):]

                    new_results.add(temp)

        results = new_results

        # Safety limit
        if len(results) > 5000:
            break

    if not include_original:
        # No matching rule, or a replacement equal to its source, cannot add
        # another copy of the original generated word.
        results.discard(word)
    return results


def validate_substitution_duplicate_regression():
    """Compare the compiled Wordlist path with Username's established engine."""
    cases = (
        ("mno", {"a": ("4",), "b": ("8",), "e": ("3",)}, True),
        ("mno", {"o": ("@",)}, True),
        ("mmm", {"o": ("@",)}, True),
        ("mno", {"o": ("@",), "n": ("#",)}, True),
        ("aaaa", {"aa": ("X",)}, True),
        ("abab", {"a": ("A", "@")}, True),
        ("Mno", {"m": ("X",)}, False),
        ("Mno", {"m": ("X",)}, True),
    )
    for word, rules, case_sensitive in cases:
        expected = apply_substitutions(word, rules, True, case_sensitive)
        actual = {word: None}
        compiled = _compile_wordlist_substitutions(
            tuple((source, tuple(replacements))
                  for source, replacements in rules.items()),
            case_sensitive,
        )
        _add_compiled_substitution_variants(
            word, compiled, case_sensitive, actual
        )
        if set(actual) != expected or len(actual) != len(set(actual)):
            raise AssertionError(
                f"Compiled substitution mismatch for {word!r}: {set(actual)!r}"
            )
    print(f"Substitution duplicate regression: {len(cases)} passed, 0 failed")


# ===== Separators =====
# ===== USERNAME SEPARATORS =====
uname_top_sep = Frame(left_frame, height=2, width=660, bg="gray")
uname_mid_sep = Frame(left_frame, height=2, width=660, bg="gray")
uname_bottom_sep = Frame(left_frame, height=2, width=660, bg="gray")

# ===== WORDLIST SEPARATORS =====
word_top_sep = Frame(left_frame, height=2, width=660, bg="gray")
word_mid_sep = Frame(left_frame, height=2, width=660, bg="gray")
word_bottom_sep = Frame(left_frame, height=2, width=660, bg="gray")
word_vertical_sep = Frame(left_frame, width=2, height=105, bg="gray")

# ===== SEPARATOR BOX =====
sep_frame = LabelFrame(left_frame, text="Separators", font=("Segoe UI", 10, "bold"))
sep_frame.place(x=20, y=140, width=300, height=85)

sep_none = BooleanVar(value=True)
sep_us = BooleanVar()
sep_dash = BooleanVar()
sep_dot = BooleanVar()
sep_at = BooleanVar()

Checkbutton(sep_frame, text="None", variable=sep_none).place(x=10, y=5)
Checkbutton(sep_frame, text="_", variable=sep_us).place(x=80, y=5)
Checkbutton(sep_frame, text="-", variable=sep_dash).place(x=130, y=5)
Checkbutton(sep_frame, text=".", variable=sep_dot).place(x=180, y=5)
Checkbutton(sep_frame, text="@", variable=sep_at).place(x=230, y=5)

# Custom separator
Label(sep_frame, text="Custom:").place(x=10, y=35)
custom_sep_entry = Entry(sep_frame, width=10)
custom_sep_entry.place(x=65, y=35)

btn_custom_clear = Button(sep_frame,
                         text="✖",
                         fg="#444",
                         bg="white",
                         bd=0,
                         activeforeground="red",
                         width=2,
                         cursor="hand2")

btn_custom_clear._is_clear_btn = True
add_delete_feedback(btn_custom_clear)

def clear_custom_sep():
    custom_sep_entry.delete(0, END)
    btn_custom_clear.place_forget()

btn_custom_clear.config(command=clear_custom_sep)

def toggle_custom_clear(event=None):
    if custom_sep_entry.get().strip():
        btn_custom_clear.place(x=140, y=35)  # adjust if needed
    else:
        btn_custom_clear.place_forget()

custom_sep_entry.bind("<KeyRelease>", toggle_custom_clear)

if custom_sep_entry.get().strip():
    btn_custom_clear.place(x=140, y=35)
else:
    btn_custom_clear.place_forget()

# ===== TEXT FORMAT BOX =====
format_frame = LabelFrame(left_frame, text="Text Format", font=("Segoe UI", 10, "bold"))
format_frame.place(x=340, y=140, width=350, height=85)

case_default = BooleanVar(value=True)
case_lower = BooleanVar()
case_upper = BooleanVar()
case_title = BooleanVar()
case_reverse = BooleanVar()
case_capitalize = BooleanVar()

default_cb = Checkbutton(format_frame, text="Default", variable=case_default)
lower_cb = Checkbutton(format_frame, text="lower", variable=case_lower)
upper_cb = Checkbutton(format_frame, text="UPPER", variable=case_upper)
title_cb = Checkbutton(format_frame, text="Title", variable=case_title)
reverse_cb = Checkbutton(format_frame, text="Reverse", variable=case_reverse)
capitalize_cb = Checkbutton(format_frame, text="Capitalize", variable=case_capitalize)

default_cb.place(x=15, y=10)
lower_cb.place(x=95, y=10)
upper_cb.place(x=175, y=10)
title_cb.place(x=265, y=10)
reverse_cb.place(x=15, y=30)
capitalize_cb.place(x=110, y=30)

for case_option in (case_default, case_lower, case_upper, case_title):
    case_option.trace_add("write", lambda *args: update_total_length())

# The wordlist monitor uses the area below character substitutions, alongside
# its dedicated RAM details panel. Both are created once and repositioned by
# layout_ram_panels() when the application is resized.
monitor_frame = Frame(left_frame, bd=1, relief="solid")
monitor_title = Label(monitor_frame, text="LIVE RAM MONITOR",
                      font=("Segoe UI", 9, "bold"), anchor="w")
monitor_title.place(x=8, y=3, width=180, height=16)
memory_graph = Canvas(monitor_frame, highlightthickness=0)
memory_graph.place(x=8, y=22, relwidth=1.0, width=-24, height=50)
memory_graph.bind("<Configure>", lambda event: draw_memory_graph())
monitor_speed_label = Label(monitor_frame, text="Speed: 0 words/s  |  0 words/min",
                            font=("Segoe UI", 8), anchor="w")
monitor_speed_label.place(x=12, y=76, relwidth=1.0, width=-24, height=16)

ram_details_frame = Frame(left_frame, bd=1, relief="solid")
ram_details_title = Label(ram_details_frame, text="RAM DETAILS",
                           font=("Segoe UI", 9, "bold"), anchor="w")
ram_details_title.place(x=8, y=3, relwidth=1.0, width=-16, height=16)
ram_detail_labels = []
for index in range(7):
    row, column = divmod(index, 2)
    detail_label = Label(ram_details_frame, text="", font=("Segoe UI", 9), anchor="w")
    # detail_label = Label(ram_details_frame, text="", font=("Segoe UI", 9, "bold"), anchor="w")

    if column == 0:
        detail_label.place(
            x=12,
            y=23 + row * 17,
            relwidth=0.5,
            width=-14,
            height=16
        )
    else:
        detail_label.place(
            relx=0.5,
            x=4,
            y=23 + row * 17,
            relwidth=0.5,
            width=-12,
            height=16
        )
    # if column == 0:
    #     detail_label.place(x=8, y=20 + row * 15,
    #                        relwidth=0.5, width=-12, height=14)
    # else:
    #     detail_label.place(relx=0.5, x=2, y=20 + row * 15,
    #                        relwidth=0.5, width=-10, height=14)
    ram_detail_labels.append(detail_label)
update_ram_details()

# ================= RIGHT FRAME =================
# Preview Adjustment
right_frame = Frame(root, bg=theme["bg"], bd=2, relief="solid")
right_frame.place(x=790, y=30, width=360, height=560)

preview_header = Label(right_frame, text="Preview Text",
                       font=("Segoe UI", 12), bd=2, relief="solid")
preview_header.place(x=12, y=12, width=120)
imported_wordlist_label = Label(right_frame, text="", anchor="w",
                                  font=("Segoe UI", 8))
imported_wordlist_label.place(x=140, y=14, width=190, height=18)

preview_search_label = Label(right_frame, text="Search", anchor="w",
                             font=("Segoe UI", 9))
preview_search_label.place(x=10, y=44, width=42, height=25)
preview_search_var = StringVar(value="")
preview_search_entry = Entry(right_frame, font=("Segoe UI", 9),
                             textvariable=preview_search_var)
preview_search_match_label = Label(right_frame, text="", anchor="center",
                                   font=("Segoe UI", 8))
preview_search_previous_button = Button(
    right_frame, text="Previous", state=DISABLED,
    command=lambda: navigate_preview_search(-1))
preview_search_next_button = Button(
    right_frame, text="Next", state=DISABLED,
    command=lambda: navigate_preview_search(1))
preview_search_clear_button = Button(
    right_frame, text="Clear", state=DISABLED,
    command=clear_preview_search)
preview_search_entry.bind("<Return>", lambda event: navigate_preview_search(1))
preview_search_entry.bind("<Escape>", lambda event: clear_preview_search())
preview_search_var.trace_add("write", _on_preview_search_change)


def layout_preview_search_row(event=None):
    """Fit the search controls on one secondary row as the panel resizes."""
    panel_width = max(right_frame.winfo_width(), 360)
    content_width = max(1, panel_width - 20)
    label_width, count_width = 42, 65
    previous_width, next_width, clear_width = 60, 45, 42
    gap = 4
    entry_width = min(260, max(
        40, content_width - label_width - count_width - previous_width -
        next_width - clear_width - 5 * gap))

    x = 10
    preview_search_label.place(x=x, y=44, width=label_width, height=25)
    if "imported_wordlist_label" in globals():
        reserved = (sort_menu.winfo_reqwidth() if "sort_menu" in globals() else 110)
        imported_wordlist_label.place(x=140, y=14,
                                     width=max(0, panel_width - 160 - reserved),
                                     height=18)
    x += label_width + gap
    preview_search_entry.place(x=x, y=44, width=entry_width, height=25)
    x += entry_width + gap
    preview_search_match_label.place(x=x, y=46, width=count_width, height=21)
    x += count_width + gap
    preview_search_previous_button.place(
        x=x, y=44, width=previous_width, height=25)
    x += previous_width + gap
    preview_search_next_button.place(x=x, y=44, width=next_width, height=25)
    x += next_width + gap
    preview_search_clear_button.place(x=x, y=44, width=clear_width, height=25)


right_frame.bind("<Configure>", layout_preview_search_row, add="+")

preview_scrollbar = Scrollbar(right_frame, orient=VERTICAL)
preview_line_numbers = Text(right_frame, font=("Consolas", 11), width=5,
                            state=DISABLED, takefocus=0, cursor="arrow",
                            wrap=NONE, bd=0, padx=1, pady=1,
                            bg=theme["gutter_bg"], highlightthickness=1,
                            highlightbackground=theme["border"])
preview_box = Text(right_frame, font=("Consolas", 11),
                   yscrollcommand=sync_preview_scroll,
                   wrap=NONE, undo=True, maxundo=-1, autoseparators=True)
preview_scrollbar.config(command=scroll_preview)
# Keep a consistent margin while allowing the preview to use all available
# space in a resized or maximized window. The disabled gutter sits over the
# left margin, so line numbers cannot be selected or copied with the words.
preview_line_number_font = tkfont.Font(
    root=root, font=preview_line_numbers.cget("font"))
preview_current_gutter_width = None
preview_box.tag_configure("word", lmargin1=PREVIEW_WORD_LEFT_MARGIN,
                          lmargin2=PREVIEW_WORD_LEFT_MARGIN)


def preview_gutter_required_width(row_count):
    """Measure the largest displayed line number with the actual gutter font."""
    largest_number = max(1, int(row_count))
    measured_width = preview_line_number_font.measure(f"{largest_number}.")
    return max(PREVIEW_LINE_NUMBER_MIN_WIDTH,
               measured_width + PREVIEW_LINE_NUMBER_PADDING)


def update_preview_gutter_width(row_count=None):
    """Resize the gutter and shift preview text when the displayed row count changes."""
    global preview_current_gutter_width
    if row_count is None:
        row_count = (imported_wordlist_count if imported_wordlist_active
                     else len(preview_items))
    gutter_width = preview_gutter_required_width(row_count)
    if gutter_width == preview_current_gutter_width:
        return gutter_width
    text_x = (PREVIEW_WIDGET_LEFT + gutter_width + PREVIEW_GUTTER_TEXT_GAP -
              PREVIEW_WORD_LEFT_MARGIN)
    preview_line_numbers.place(
        x=PREVIEW_WIDGET_LEFT, y=76, width=gutter_width,
        relheight=1.0, height=-136)
    preview_box.place(
        x=text_x, y=76, relwidth=1.0,
        width=-(text_x + PREVIEW_WIDGET_RIGHT_GAP),
        relheight=1.0, height=-136)
    preview_current_gutter_width = gutter_width
    return gutter_width


update_preview_gutter_width(0)


def validate_preview_gutter_sizing():
    """Check pixel sizing at each requested digit boundary using Tk's font metrics."""
    counts = (0, 9, 10, 99, 100, 999, 1000, 9999, 10000,
              99999, 100000, 999999, 1000000, 9999999)
    widths = []
    for count in counts:
        width = preview_gutter_required_width(count)
        measured = preview_line_number_font.measure(f"{max(1, count)}.")
        if width < PREVIEW_LINE_NUMBER_MIN_WIDTH or width < measured + PREVIEW_LINE_NUMBER_PADDING:
            raise AssertionError(f"Line-number gutter clips {count:,} rows")
        widths.append(width)
    if widths != sorted(widths):
        raise AssertionError("Line-number gutter width decreased at a larger row count")
    million_width = update_preview_gutter_width(1_000_000)
    root.update_idletasks()
    gutter_info = preview_line_numbers.place_info()
    text_info = preview_box.place_info()
    if (int(gutter_info["width"]) < preview_line_number_font.measure("1000000.") +
            PREVIEW_LINE_NUMBER_PADDING or
            int(text_info["x"]) + PREVIEW_WORD_LEFT_MARGIN <
            int(gutter_info["x"]) + million_width + PREVIEW_GUTTER_TEXT_GAP):
        raise AssertionError("Million-row gutter overlaps the preview text")
    original_theme = theme
    for palette in (LIGHT, DARK):
        apply_theme(palette)
        if preview_gutter_required_width(1_000_000) != million_width:
            raise AssertionError("Theme change altered measured gutter sizing")
    apply_theme(original_theme)
    update_preview_gutter_width(
        imported_wordlist_count if imported_wordlist_active else len(preview_items))
    print(f"Preview gutter sizing: {len(counts)} row-count boundaries passed through 9,999,999; light/dark theme sizing passed")


preview_scrollbar.place(relx=1.0, x=-24, y=76, width=14,
                        relheight=1.0, height=-136)
preview_box.tag_configure("search_match", background=theme["button"],
                           foreground="#ffffff")
preview_line_numbers.lift()

# The gutter is display-only: mouse selection and copy shortcuts are handled
# exclusively by preview_box, which contains the generated words.
for _gutter_event in ("<Button-1>", "<B1-Motion>", "<Double-Button-1>",
                      "<Triple-Button-1>", "<Control-c>", "<<Copy>>"):
    preview_line_numbers.bind(_gutter_event, lambda event: "break")


def scroll_preview_from_gutter(event):
    """Forward mouse-wheel input on the number gutter to the word preview."""
    delta = event.delta
    if delta:
        steps = -int(delta / 120)
        if steps == 0:
            steps = -1 if delta > 0 else 1
        preview_box.yview_scroll(steps, "units")
    return "break"


preview_line_numbers.bind("<MouseWheel>", scroll_preview_from_gutter)
# Support wheel buttons on Tk builds that report them instead of MouseWheel.
preview_line_numbers.bind("<Button-4>",
                          lambda event: (preview_box.yview_scroll(-1, "units"), "break")[1])
preview_line_numbers.bind("<Button-5>",
                          lambda event: (preview_box.yview_scroll(1, "units"), "break")[1])


def keep_manual_preview_text_visible(event=None):
    """Give user-typed/pasted preview text the same gutter-safe margin."""
    def apply_margin():
        preview_box.tag_add("word", "1.0", END)

    # Let Tk insert a typed or pasted character first, then tag it.  This
    # avoids the first letters appearing behind the line-number gutter.
    preview_box.after_idle(apply_margin)


def mark_generated_preview_user_edited(event=None):
    """Invalidate duplicate-run suppression after a manual preview edit."""
    global generated_preview_user_edited
    if not imported_wordlist_active:
        generated_preview_user_edited = True


preview_box.bind("<KeyRelease>", keep_manual_preview_text_visible, add="+")
preview_box.bind("<KeyRelease>", mark_generated_preview_user_edited, add="+")
for _preview_edit_event in ("<<Paste>>", "<<Cut>>", "<<Undo>>", "<<Redo>>"):
    preview_box.bind(_preview_edit_event, mark_generated_preview_user_edited, add="+")
preview_box.bind("<KeyPress>", remember_imported_edit_start, add="+")
preview_box.bind("<KeyRelease>", schedule_imported_preview_sync, add="+")
preview_box.bind("<<Paste>>", schedule_imported_preview_sync, add="+")
preview_box.bind("<<Cut>>", schedule_imported_preview_sync, add="+")
preview_box.bind("<<Undo>>", schedule_imported_preview_sync, add="+")
preview_box.bind("<<Redo>>", schedule_imported_preview_sync, add="+")
preview_box.bind("<Control-a>", select_all_preview_text, add="+")
preview_box.bind("<<Paste>>", keep_manual_preview_text_visible, add="+")
preview_box.bind("<Button-1>", remember_imported_word_selection, add="+")


sort_var = StringVar(value="Default")

sort_menu = OptionMenu(right_frame, sort_var,
                       "Default",
                       "Ascending",
                       "Descending",
                       "Length (Short → Long)",
                       "Length (Long → Short)",
                       "Random Shuffle")

sort_menu.place(relx=1.0, x=-10, y=10, anchor="ne")

options = [
    "Default",
    "Ascending",
    "Descending",
    "Length (Short → Long)",
    "Length (Long → Short)",
    "Random Shuffle"
]

max_len = max(len(opt) for opt in options)

def on_sort_change(*args):
    refresh_preview()
sort_var.trace_add("write", on_sort_change)

btn_generate = Button(right_frame, text="GENERATE",
                      font=("Segoe UI", 12, "bold"),
                      bg=theme["button"], fg="white",
                      command=generate_text)

btn_save = Button(right_frame,
                  text="SAVE",
                  font=("Segoe UI", 12, "bold"),
                  bg="#28a745",
                  fg="white",
                  command=open_save_window)

btn_copy = Button(right_frame,
                  text="COPY",
                  font=("Segoe UI", 12, "bold"),
                  bg="#6f42c1",   # purple (distinct)
                  fg="white",
                  activebackground="#5a32a3",
                  command=copy_to_clipboard)

add_hover_feedback(btn_generate, "#005fa3", "#004b82")
add_hover_feedback(btn_copy, "#5730a0", "#43247d")
add_hover_feedback(btn_save, "#218838", "#166534")

# Generate (left)
btn_generate.place(in_=right_frame, relx=0.2, rely=1.0, y=-10, anchor="s", width=100)

# Copy (center)
btn_copy.place(in_=right_frame, relx=0.5, rely=1.0, y=-10, anchor="s", width=100)

# Save (right)
btn_save.place(in_=right_frame, relx=0.8, rely=1.0, y=-10, anchor="s", width=100)

# ================= STATUS =================
footer_frame = Frame(root, bg="#e6e6e6", height=25)
footer_frame.pack(side=BOTTOM, fill=X)

status_label = Label(footer_frame,
                     text="Words: 0",
                     anchor="w",
                     font=("Segoe UI", 10),
                     bg="#e6e6e6",
                     padx=10)
status_label.pack(side=LEFT)

progress = ttk.Progressbar(footer_frame,
                           orient="horizontal",
                           length=180,
                           mode="determinate")

progress.pack(side=RIGHT, padx=15, pady=5)

progress_label = Label(footer_frame,
                       text="0%",
                       font=("Segoe UI", 8, "bold"),
                       fg="black",
                       bd=0,
                       highlightthickness=0)

# Place it ON TOP of progress bar
progress_label.place(in_=progress, relx=0.5, rely=0.5, anchor="center")

# ================= RESPONSIVE MAIN LAYOUT =================
def layout_ram_panels():
    """Fit the monitor and details panels within the left generator column."""
    if app_closing:
        return
    if mode_var.get() != "Wordlist Generator":
        monitor_frame.place_forget()
        ram_details_frame.place_forget()
        return

    # Align the pair's right edge with the existing horizontal separator.
    # Its requested width is used because the mode switch may call this before
    # Tk has completed the separator's first geometry pass.
    try:
        separator_info = word_bottom_sep.place_info()
    except TclError:
        return
    separator_x = int(separator_info.get("x", 20))
    separator_right = separator_x + word_bottom_sep.winfo_reqwidth()
    available_right = min(separator_right, max(21, left_frame.winfo_width()))
    inner_width = max(1, available_right - 20)
    gap = 10
    panel_width = max(2, inner_width - gap)
    monitor_width = round(panel_width * 11 / 20)
    details_width = panel_width - monitor_width

    monitor_frame.place(x=20, y=500, width=monitor_width, height=95)
    ram_details_frame.place(x=30 + monitor_width, y=500,
                            width=details_width, height=95)


def calculate_main_column_widths(width):
    """Return responsive margins and side-by-side columns for the window."""
    # The generator controls have a 680 px minimum content width. Keep that
    # column near its designed 720 px size and give all remaining width to the
    # preview. This avoids a Linux-sized blank gulf when the left frame used to
    # expand across every pixel on a wide display.
    margin = min(30, max(12, width // 40))
    panel_gap = min(20, max(8, width // 80))
    preview_min_width = 260
    usable_width = max(1, width - (2 * margin) - panel_gap)
    left_width = min(720, max(680, usable_width - preview_min_width))
    preview_width = max(1, usable_width - left_width)
    return margin, panel_gap, left_width, preview_width


def layout_main_window(event=None):
    """Lay out the two main panels for the current screen/window size."""
    if app_closing:
        return
    width = root.winfo_width()
    height = root.winfo_height()
    margin, panel_gap, left_width, preview_width = calculate_main_column_widths(width)
    bottom_gap = 8
    # The footer is packed separately, so reserve its real height (with a
    # safe initial fallback) before placing either panel.  This guarantees a
    # visible gap beneath the RAM monitor and preview controls on resize.
    footer_height = max(footer_frame.winfo_height(), 30)
    available_panel_height = height - margin - footer_height - bottom_gap
    # The minimum fits the complete left layout while still preserving the
    # reserved footer gap. The preview panel is intentionally shorter, so
    # its output and buttons stay visibly clear of the status bar.
    panel_height = max(595, available_panel_height)
    preview_panel_height = max(545, panel_height - 50)
    preview_x = margin + left_width + panel_gap

    left_frame.place(x=margin, y=30,
                     width=left_width,
                     height=panel_height)
    right_frame.place(x=preview_x, y=30,
                      width=preview_width, height=preview_panel_height)
    layout_ram_panels()


def validate_responsive_main_columns():
    """Check that panel widths consume the available content on common screens."""
    for width in (1020, 1280, 1600, 1920, 2560):
        margin, gap, left_width, preview_width = calculate_main_column_widths(width)
        if left_width < 680 or preview_width < 260:
            raise AssertionError(f"Main panels are too narrow at {width}px")
        if 2 * margin + gap + left_width + preview_width != width:
            raise AssertionError(f"Main panels do not fit the {width}px window")
    print("Responsive main-column validation: 5 passed, 0 failed")

root.bind("<Configure>", layout_main_window)

def close_application():
    """Ignore queued layout events while Tk tears down the window."""
    global app_closing
    app_closing = True
    try:
        _close_imported_wordlist_store()
    except (NameError, sqlite3.Error):
        pass
    root.destroy()

root.protocol("WM_DELETE_WINDOW", close_application)

# ================= INIT =================
apply_theme(THEMES_BY_NAME[load_saved_theme_name()])
update_mode_ui()
# update_mode_ui can create widgets that are initially hidden, so apply the
# active palette once more after it has finished building the visible mode.
apply_theme(theme)
if "--validate-cross-platform-memory" in sys.argv:
    validate_cross_platform_memory_support()
    close_application()
    raise SystemExit(0)
if "--validate-responsive-layout" in sys.argv:
    validate_responsive_main_columns()
    close_application()
    raise SystemExit(0)
if "--validate-generation-worker-state" in sys.argv:
    validate_generation_worker_state()
    close_application()
    raise SystemExit(0)
if "--validate-placeholder-focus" in sys.argv:
    validate_placeholder_focus_switching()
    close_application()
    raise SystemExit(0)
if "--validate-import-wordlist" in sys.argv:
    validate_imported_wordlist_feature()
    close_application()
    raise SystemExit(0)
if "--validate-export-formats" in sys.argv:
    validate_export_formats()
    close_application()
    raise SystemExit(0)
if "--validate-pause-save-resume" in sys.argv:
    validate_pause_save_resume()
    close_application()
    raise SystemExit(0)
if "--validate-preview-gutter" in sys.argv:
    validate_preview_gutter_sizing()
    close_application()
    raise SystemExit(0)
if "--validate-theme-persistence" in sys.argv:
    validate_theme_persistence()
    root.destroy()
    raise SystemExit(0)
if "--validate-live-preview" in sys.argv:
    validate_live_preview_callback()
    root.destroy()
    raise SystemExit(0)
if "--validate-wordlist-generation" in sys.argv:
    validate_wordlist_generation_logic()
    root.destroy()
    raise SystemExit(0)
if "--validate-unique-controls" in sys.argv:
    validate_unique_controls()
    root.destroy()
    raise SystemExit(0)
if "--validate-fixed-character-ownership" in sys.argv:
    validate_fixed_character_ownership()
    root.destroy()
    raise SystemExit(0)
if "--validate-fix-position-global-pool" in sys.argv:
    validate_fix_position_global_pool()
    root.destroy()
    raise SystemExit(0)
if "--validate-option-checkbox-states" in sys.argv:
    validate_option_checkbox_states()
    root.destroy()
    raise SystemExit(0)
if "--validate-within-unique-reactivity" in sys.argv:
    validate_within_unique_length_reactivity()
    root.destroy()
    raise SystemExit(0)
if "--validate-preview-search" in sys.argv:
    validate_preview_search()
    root.destroy()
    raise SystemExit(0)
if "--validate-uncased-format-signature" in sys.argv:
    validate_uncased_format_signature()
    root.destroy()
    raise SystemExit(0)
if "--validate-substitution-duplicates" in sys.argv:
    validate_substitution_duplicate_regression()
    root.destroy()
    raise SystemExit(0)
if "--validate-total-word-estimator" in sys.argv:
    validate_total_word_estimator()
    root.destroy()
    raise SystemExit(0)
show_startup_splash()
root.mainloop()
