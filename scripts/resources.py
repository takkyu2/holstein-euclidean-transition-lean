"""Sample aggregate Linux process-tree RSS and machine load during verification.

Run with a single PID belonging to the current user. This program only reads
/proc. The sum of RSS counts shared mappings once per process. Peaks from two
second samples supplement the exact per-process information from GNU time.
"""
import os
from pathlib import Path
import sys
import time

PAGE_KIB = os.sysconf("SC_PAGE_SIZE") // 1024
TICKS = os.sysconf("SC_CLK_TCK")


def processes():
    result = {}
    for p in Path("/proc").glob("[0-9]*/stat"):
        try:
            fields = p.read_text().rsplit(")", 1)[1].split()
            # Fields in proc_pid_stat after pid and comm, starting with state.
            if fields[0] == "Z":
                continue
            cpu = sum(int(n) for n in fields[11:15])
            result[int(p.parent.name)] = (int(fields[1]), int(fields[17]), cpu,
                                          max(0, int(fields[21])) * PAGE_KIB, fields[19])
        except (OSError, UnicodeError, IndexError, ValueError):
            continue
    return result


def descendants(ps, pid):
    ids = {pid}
    while True:
        new = {child for child, info in ps.items() if info[0] in ids} - ids
        if not new:
            return [ps[i] for i in ids]
        ids.update(new)


def watch(pid):
    if Path(f"/proc/{pid}").owner() != Path("/proc/self").resolve().owner():
        raise SystemExit("Expected a process of the current user")
    stamp = processes()[pid][-1]
    start = last = time.monotonic()
    previous, counter = None, 0
    peak_rss = peak_procs = peak_threads = span_rss = 0
    print("elapsed_s process_count thread_count window_max_sum_rss_KiB "
          "avg_cores load_1min mem_available_KiB")
    while True:
        ps = processes()
        if pid not in ps or ps[pid][-1] != stamp:
            break
        rows = descendants(ps, pid)
        rss, threads, cpu = (sum(row[i] for row in rows) for i in [3, 1, 2])
        span_rss = max(span_rss, rss)
        peak_rss = max(peak_rss, rss)
        peak_procs = max(peak_procs, len(rows))
        peak_threads = max(peak_threads, threads)
        now = time.monotonic()
        if previous is None or now - last >= 60:
            cores = max(0, (cpu - previous) / TICKS / (now - last)) if previous is not None else 0
            available = next(int(s.split()[1]) for s in Path("/proc/meminfo").read_text().splitlines()
                             if s.startswith("MemAvailable:"))
            print(f"{now-start:.1f} {len(rows)} {threads} {span_rss} {cores:.2f} "
                  f"{os.getloadavg()[0]:.2f} {available}", flush=True)
            previous, last, span_rss = cpu, now, 0
        counter += 1
        time.sleep(2)
    print(f"samples={counter} max_sum_rss_KiB={peak_rss} max_processes={peak_procs} "
          f"max_threads={peak_threads}", flush=True)


if __name__ == "__main__":
    watch(int(sys.argv[1]))
