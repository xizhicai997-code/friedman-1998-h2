"""Compile all VB00..VB35, PB00..PB35, and Unconditional.lean in Lean 4.24.0.

Requires `lean` (4.24.0) on PATH and `LEAN_PATH` containing `lean/width`, `lean/core`,
and mathlib v4.24.0 (e.g. run inside `lake env` from `lean/core` with `LEAN_PATH`
prepended by `lean/width`). Also expects `Catalog.{dll,so,dylib}` (optional, speeds up
VB00..35) and pre-generated `GB/CB/VB00..35.lean` (via `prepare.py` + `recipes.py` + `replay_all.py`).
"""
import concurrent.futures
import os
import subprocess
import sys
import time
from pathlib import Path

FW = Path(__file__).resolve().parent
FL = FW.parent / "core"
os.chdir(FW)

lp = [str(FW), str(FL)]
if os.environ.get("LEAN_PATH"):
    lp.append(os.environ["LEAN_PATH"])
os.environ["LEAN_PATH"] = os.pathsep.join(lp)

PLUGIN_EXT = ".dll" if os.name == "nt" else (".dylib" if sys.platform == "darwin" else ".so")


def run_lean(mod: str, plugin: str | None = None):
    t0 = time.monotonic()
    cmd = ["lean", "-j1", "-s65536"]
    if plugin and (FW / plugin).exists():
        cmd += [f"--plugin={plugin}"]
    cmd += ["-o", f"{mod}.olean", f"{mod}.lean"]
    p = subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    dt = time.monotonic() - t0
    if p.returncode != 0:
        raise RuntimeError(f"{mod} FAILED ({dt:.2f}s):\n{p.stdout}")
    return mod, dt, p.stdout


def build_band(i: int):
    tag = f"B{i:02d}"
    v_mod, p_mod = f"V{tag}", f"P{tag}"
    v_t = 0.0
    if not (FW / f"{v_mod}.olean").exists():
        _, v_t, _ = run_lean(v_mod, f"./Catalog{PLUGIN_EXT}")
    _, p_t, _ = run_lean(p_mod, None)
    return f"{tag} OK V={v_t:.2f}s P={p_t:.2f}s"


def main():
    t_all = time.monotonic()
    workers = int(os.getenv("JOBS", "4"))
    lines = []
    with concurrent.futures.ThreadPoolExecutor(max_workers=workers) as pool:
        futs = [pool.submit(build_band, i) for i in range(36)]
        for f in concurrent.futures.as_completed(futs):
            line = f.result()
            lines.append(line)
            print(line, flush=True)
    lines.sort()
    (FW / "verify_bands.log").write_text("\n".join(lines) + "\n", encoding="utf-8", newline="\n")
    print("=== Compiling Unconditional.lean ===", flush=True)
    _, ut, uout = run_lean("Unconditional", None)
    print(f"Unconditional.lean OK ({ut:.2f}s)", flush=True)
    print(uout, flush=True)
    (FW / "unconditional.log").write_text(uout, encoding="utf-8", newline="\n")
    print(f"ALL DONE in {time.monotonic() - t_all:.2f}s", flush=True)


if __name__ == "__main__":
    main()
