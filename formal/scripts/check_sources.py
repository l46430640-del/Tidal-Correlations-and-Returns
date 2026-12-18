"""Validate the tracked source inventory and pinned dependency configuration."""

# Adapted from ERA-STATISTICS-FORMAL; see UPSTREAM-LICENSE.txt.

import json
import os
from pathlib import Path
import re
import subprocess
import tomllib
from urllib.parse import urlparse


TOP_LEVEL = {
    "Tidal.lean", "Audit.lean", "Replay.lean", "lean-toolchain", "lakefile.toml", "lake-manifest.json",
    "README.md", "LICENSE", "UPSTREAM-LICENSE.txt", ".gitignore", ".gitattributes",
    "scripts/check_formal.py", "scripts/check_sources.py", "scripts/fetch_mathlib_cache.py",
}


def lean_code(text):
    """Remove nested Lean comments while retaining strings and token boundaries."""
    output = []
    i = 0
    while i < len(text):
        if text.startswith("/-", i):
            start = i
            depth = 1
            i += 2
            while depth and i < len(text):
                if text.startswith("/-", i):
                    depth += 1
                    i += 2
                elif text.startswith("-/", i):
                    depth -= 1
                    i += 2
                else:
                    i += 1
            if depth:
                raise ValueError("Unterminated block comment")
            output.append(" " + "\n" * text.count("\n", start, i))
        elif text.startswith("--", i):
            end = text.find("\n", i)
            i = len(text) if end < 0 else end
            output.append(" ")
        elif text[i] == '"':
            start = i
            i += 1
            while i < len(text):
                if text[i] == "\\":
                    i += 2
                elif text[i] == '"':
                    i += 1
                    break
                else:
                    i += 1
            output.append(text[start:i])
        else:
            output.append(text[i])
            i += 1
    return "".join(output)


def imports(code):
    return re.findall(r"^import\s+([\w.]+)\s*$", code, re.M)


def theorem_locations(sources):
    """Locate the public theorems in the project's namespace/section layout."""
    locations = {}
    for path, code in sources.items():
        if not path.startswith("Tidal/"):
            continue
        stack = []
        for number, line in enumerate(code.splitlines(), 1):
            if line.startswith("namespace "):
                stack.append(line.split()[1])
            elif re.match(r"^(?:noncomputable )?section\b", line):
                stack.append("")
            elif re.match(r"^end\b", line) and stack:
                stack.pop()
            elif match := re.match(r"^(?:@\[[^]]+\] )?(?:protected )?theorem\s+([\w.']+)", line):
                name = ".".join(filter(None, [*stack, match[1]])).split("_root_.")[-1]
                locations[name] = (path, number)
    return locations


def check_coverage(index, sources, errors):
    """Check theorem links and the numbering in the proof guide."""
    audited = re.findall(r"^#print axioms (Tidal\.[\w.']+)$", sources.get("Audit.lean", ""), re.M)
    names = set(audited)
    if len(names) != len(audited):
        errors.append("Repeated #print axioms entry")
    locations = theorem_locations(sources)
    for name in sorted(names - locations.keys()):
        errors.append(f"Missing theorem in source inventory: {name}")
    refs = re.findall(r"\[`([\w.']+)`\]\((Tidal/[\w/]+\.lean)#L(\d+)\)", index)
    linked = set()
    for name, path, line in refs:
        full = "Tidal." + name
        linked.add(full)
        if full not in names or locations.get(full) != (path, int(line)):
            errors.append(f"Missing audit or stale anchor for {full}: {path}:{line}")
    required = {"Tidal.AreaWave.existence", "Tidal.Letter.exists_full_letter",
                "Tidal.Letter.exists_assembled_letter"}
    if not required.issubset(linked) or index.count(".lean#L") != len(refs):
        errors.append("Missing main theorem or malformed Lean link in README.md")
    labels = re.findall(r"^\| (\(\d+\)|Fig\. \d+) \|", index, re.M)
    expected = [f"({i})" for i in range(1, 29)]
    expected.insert(6, "Fig. 1")
    if labels != expected:
        errors.append("Missing or misplaced equation or figure in the proof guide")
    return len(labels), len(linked), len(names)


def inventory(root, archive):
    if not archive:
        files = subprocess.check_output(["git", "ls-files", "-z"], cwd=root).decode()
        return [p for p in files.split("\0") if p]
    files = []
    for directory, dirs, names in os.walk(root):
        dirs[:] = [d for d in dirs if d not in {".git", ".lake", "__pycache__"}]
        base = Path(directory).relative_to(root)
        files.extend((base / name).as_posix() for name in names)
    return sorted(files)


def main(*, archive=False):
    root = Path(__file__).resolve().parents[1]
    tracked = inventory(root, archive)
    errors = []
    modules = set()
    sources = {}
    sensitive = re.compile(
        r"\b[A-Za-z]:[\\/]|/(?:Users|home|root)/[\w.-]+|"
        r"gh[pousr]_[A-Za-z0-9]{20,}|github_pat_[A-Za-z0-9_]{20,}|"
        r"AKIA[A-Z0-9]{16}|-----BEGIN [A-Z ]*PRIVATE KEY-----"
    )
    for name in tracked:
        path = root / name
        if path.is_symlink():
            errors.append(f"Symbolic link: {name}")
        if name not in TOP_LEVEL and not (name.startswith("Tidal/") and name.endswith(".lean")):
            errors.append(f"Unexpected file: {name}")
        text = path.read_text(encoding="utf-8")
        if sensitive.search(text):
            errors.append(f"Possible machine path or credential in {name}")
        if name.endswith(".lean"):
            code = lean_code(text)
            sources[name] = code
            if re.search(r"\b(?:sorry|sorryAx|admit|axiom|unsafe|native_decide)\b", code):
                errors.append(f"Forbidden declaration or proof technique in {name}")
            if name.startswith("Tidal/"):
                modules.add(name[:-5].replace("/", "."))
    if not modules:
        errors.append("No proof modules are tracked")
    disk = {p.relative_to(root).as_posix() for p in (root / "Tidal").rglob("*.lean")}
    if disk - set(tracked):
        errors.append(f"Untracked modules: {sorted(disk - set(tracked))}")
    seen = set()
    pending = ["Tidal"]
    while pending:
        name = pending.pop()
        if name in seen:
            continue
        seen.add(name)
        path = name.replace(".", "/") + ".lean"
        if path not in sources:
            errors.append(f"Missing module: {name}")
            continue
        pending.extend(m for m in imports(sources[path]) if m.startswith("Tidal."))
    if modules - seen:
        errors.append(f"Unreachable from Tidal.lean: {sorted(modules - seen)}")
    if "import Tidal\n" not in sources.get("Audit.lean", ""):
        errors.append("Audit.lean must import Tidal")
    config = tomllib.loads((root / "lakefile.toml").read_text(encoding="utf-8"))
    manifest = json.loads((root / "lake-manifest.json").read_text(encoding="utf-8"))
    packages = {p["name"]: p for p in manifest["packages"]}
    if config.get("leanOptions") != {"autoImplicit": False, "warningAsError": True}:
        errors.append("Unexpected compiler options")
    if not {"mathlib", "bianchi_ix"} <= set(packages):
        errors.append("Missing upstream dependency")
    for package in packages.values():
        url = urlparse(package.get("url", ""))
        if (package.get("type") != "git" or url.scheme != "https" or url.netloc != "github.com"
                or not re.fullmatch(r"[0-9a-f]{40}", package.get("rev", ""))):
            errors.append(f"Nonportable or unpinned dependency: {package['name']}")
    for requirement in config.get("require", []):
        locked = packages.get(requirement["name"], {})
        if requirement.get("rev") != locked.get("rev") or requirement.get("git") != locked.get("url"):
            errors.append(f"Dependency lock mismatch: {requirement['name']}")
    missing = TOP_LEVEL - set(tracked)
    if missing:
        errors.append(f"Missing distribution files: {sorted(missing)}")
    labels, linked, audited = check_coverage(
        (root / "README.md").read_text(encoding="utf-8"), sources, errors
    )
    if errors:
        raise SystemExit("\n".join(errors))
    print(f"Source checks passed: {len(modules)} proof modules, {len(tracked)} source files, "
          f"{len(packages)} pinned dependencies.")
    print(f"Index: {labels} paper labels, {linked} linked theorems, {audited} explicit axiom reports.")


if __name__ == "__main__":
    main()
