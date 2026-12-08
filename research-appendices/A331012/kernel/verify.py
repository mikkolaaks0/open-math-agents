"""Rebuild the packaged local modules from a pinned 'lake env' environment."""
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess

root = Path(__file__).resolve().parent
src = root / "src"
out = root / "build"
out.mkdir(exist_ok=True)
manifest = json.loads((root / "sources.json").read_text(encoding="utf-8"))
lean = shutil.which("lean")
if not lean:
    raise SystemExit("Run this script using lake env python from the pinned project.")
version = subprocess.check_output([lean, "--version"], text=True)
if "version 4.33.1" not in version:
    raise SystemExit(f"Expected Lean 4.33.1, found {version.strip()}")
env = os.environ.copy()
env["LEAN_PATH"] = str(out) + os.pathsep + env.get("LEAN_PATH", "")
env.setdefault("LEAN_NUM_THREADS", "4")
for module, checksum in manifest.items():
    path = Path(*module.split("."))
    source = (src / path).with_suffix(".lean")
    if hashlib.sha256(source.read_bytes()).hexdigest() != checksum:
        raise SystemExit(f"Checksum mismatch for {module}")
    obj = (out / path).with_suffix(".olean")
    obj.parent.mkdir(parents=True, exist_ok=True)
    print(module, flush=True)
    subprocess.run([lean, "-R", str(src), "-o", str(obj), str(source)],
                   cwd=src, env=env, check=True)
