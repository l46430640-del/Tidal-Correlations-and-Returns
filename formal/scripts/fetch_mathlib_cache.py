"""Fetch the pinned upstream cache for the project's explicit mathlib imports."""

# Adapted from ERA-STATISTICS-FORMAL; see UPSTREAM-LICENSE.txt.

import os
from pathlib import Path
import subprocess

from check_sources import imports, lean_code


def mathlib_imports(root):
    # Only the part of BianchiIX reachable from Tidal is needed for this paper.
    roots = {"Tidal": root, "BianchiIX": root / ".lake/packages/bianchi_ix"}
    if not (roots["BianchiIX"] / "BianchiIX").is_dir():
        raise SystemExit("Run lake with MATHLIB_NO_CACHE_ON_UPDATE=1 to fetch the locked packages first.")
    seen = set()
    pending = ["Tidal"]
    while pending:
        name = pending.pop()
        if name in seen:
            continue
        seen.add(name)
        base = roots.get(name.partition(".")[0])
        if base is not None:
            path = base.joinpath(*name.split(".")).with_suffix(".lean")
            pending.extend(imports(lean_code(path.read_text(encoding="utf-8"))))
    return sorted(m for m in seen if m.partition(".")[0] == "Mathlib")


def main():
    root = Path(__file__).resolve().parents[1]
    modules = mathlib_imports(root)
    if not modules:
        raise SystemExit("No mathlib imports were found.")
    env = {**os.environ, "MATHLIB_NO_CACHE_ON_UPDATE": "1"}
    print(f"Fetching the upstream cache for {len(modules)} explicit imports and their dependencies.",
          flush=True)
    subprocess.run(["lake", "exe", "cache", "get", *modules],
                   cwd=root, env=env, check=True)


if __name__ == "__main__":
    main()
