"""Check the exact source set, compile, audit axioms and replay the proofs."""

import argparse
import os
from pathlib import Path
import subprocess
import sys

import check_sources


ROOT = Path(__file__).resolve().parents[1]


def run(*args, threads=2):
    env = dict(os.environ, LEAN_NUM_THREADS=str(threads))
    subprocess.run(args, cwd=ROOT, env=env, check=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--replay", choices=("combined", "imports", "skip"), default="combined",
        help="replay both libraries together, recheck each Tidal module from its imports, "
             "or stop after the axiom audit",
    )
    parser.add_argument(
        "--archive", action="store_true",
        help="check files in an extracted source archive instead of the Git index",
    )
    args = parser.parse_args()
    check_sources.main(archive=args.archive)
    sys.stdout.flush()
    run("lake", "--wfail", "build", "Tidal")
    lean = ("lake", "env", "lean", "-DautoImplicit=false", "-DwarningAsError=true")
    run(*lean, "-j2", "Audit.lean")
    if args.replay == "combined":
        run(*lean, "-j1", "--run", "Replay.lean", threads=1)
    elif args.replay == "imports":
        run("lake", "env", "leanchecker", "-v", "Tidal", threads=1)


if __name__ == "__main__":
    try:
        main()
    except subprocess.CalledProcessError as exc:
        sys.exit(exc.returncode)
