"""Fresh, sequential Lean kernel verification for memory-constrained machines."""
import os
import re
import shutil
import subprocess
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent
LEAN = shutil.which("lean")
if not LEAN:
    raise SystemExit("Lean 4.19.0 must be available on PATH.")
version = subprocess.check_output([LEAN, "--version"], text=True)
if "4.19.0" not in version:
    raise SystemExit("Expected Lean 4.19.0: " + version)
with tempfile.TemporaryDirectory(prefix=".verify-", dir=ROOT) as target:
    out = Path(target)
    env = dict(os.environ, LEAN_PATH=str(out))
    seen = set()

    def verify(module):
        if module in seen:
            return
        seen.add(module)
        path = ROOT / Path(*module.split(".")).with_suffix(".lean")
        if not path.is_file():
            return
        for dep in re.findall(r"^import ([A-Za-z0-9_.]+)", path.read_text(encoding="utf-8"), re.M):
            verify(dep)
        dest = out / Path(*module.split(".")).with_suffix(".olean")
        dest.parent.mkdir(exist_ok=True, parents=True)
        print("START", module, flush=True)
        subprocess.run([LEAN, "-j", "1", "-s", "65536", "-o", str(dest), str(path)],
                       cwd=ROOT, env=env, check=True)
        print("PASS", module, flush=True)

    verify("Bobbies")
    verify("Audit")
