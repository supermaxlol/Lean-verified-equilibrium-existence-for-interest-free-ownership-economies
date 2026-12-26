#!/usr/bin/env python3
"""Plan a draft check: changed modules plus their downstream dependents.

Reads the diff between a base (merge-base with main) and HEAD, builds the
import graph of formal/*.lean plus GEOverlap.lean, and emits a shard matrix
for the affected modules. Falls back to one full-build shard when the
toolchain or manifest changed, a module was deleted or renamed, or the
affected set is so large that sharding would only repeat cache restores
(a full `lake build` on the restored cache rebuilds the affected cone).
Also checks lakefile.toml roots match the formal/ files exactly, so a
lakefile-only change cannot pass with a typo or a forgotten root.
"""
import argparse
import json
import os
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
IMPORT = re.compile(r"^(?:public\s+)?import\s+(\S+)", re.M)


def git(*args):
    return subprocess.run(["git", "-C", str(ROOT), *args], check=True,
                          capture_output=True, text=True).stdout


def module_of(path):
    if path == "GEOverlap.lean":
        return "GEOverlap"
    if path.startswith("formal/") and path.endswith(".lean"):
        return path[len("formal/"):-len(".lean")].replace("/", ".")
    return None


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--base", required=True)
    ap.add_argument("--head", default="HEAD")
    ap.add_argument("--chunk", type=int, default=10,
                    help="target modules per shard")
    ap.add_argument("--max-shards", type=int, default=8)
    ap.add_argument("--full-threshold", type=int, default=200,
                    help="affected count above which one full build runs")
    args = ap.parse_args()

    # Roots must match files exactly (cheap, catches lakefile-only edits).
    lakefile = (ROOT / "lakefile.toml").read_text()
    roots = set(re.findall(r'"([A-Za-z0-9_.]+)"',
                           lakefile.split("roots = [", 1)[1].split("]", 1)[0]))
    files = {p.stem for p in (ROOT / "formal").glob("*.lean")}
    if roots != files:
        print(f"roots/files mismatch: roots-only={sorted(roots - files)[:10]} "
              f"files-only={sorted(files - roots)[:10]}", file=sys.stderr)
        return 1

    changed = git("diff", "--name-only", "--no-renames",
                  args.base, args.head).splitlines()
    deleted = git("diff", "--name-only", "--no-renames", "--diff-filter=D",
                  args.base, args.head).splitlines()
    full = bool({"lean-toolchain", "lake-manifest.json"} & set(changed)) or \
        any(p.endswith(".lean") for p in deleted)
    changed_modules = sorted({m for p in changed if (m := module_of(p))})

    # Reverse import graph over current sources.
    dependents = {}
    sources = list((ROOT / "formal").glob("*.lean")) + [ROOT / "GEOverlap.lean"]
    local = files | {"GEOverlap"}
    for src in sources:
        for imp in IMPORT.findall(src.read_text(errors="replace")):
            if imp in local:
                dependents.setdefault(imp, set()).add(src.stem)

    affected = set(changed_modules)
    stack = list(changed_modules)
    while stack:
        for dep in dependents.get(stack.pop(), ()):
            if dep not in affected:
                affected.add(dep)
                stack.append(dep)
    affected = sorted(affected)

    if full or len(affected) > args.full_threshold:
        shards = [{"shard": 0, "modules": ""}]
        mode = "full"
    elif not affected:
        shards = []
        mode = "none"
    else:
        n = min(args.max_shards,
                -(-len(affected) // max(1, args.chunk)))
        size = -(-len(affected) // n)
        shards = [{"shard": i, "modules": " ".join(affected[i * size:(i + 1) * size])}
                  for i in range(n) if affected[i * size:(i + 1) * size]]
        mode = "shards"

    print(f"changed files ({len(changed)}): {changed}")
    print(f"changed modules ({len(changed_modules)}): {changed_modules}")
    print(f"affected modules ({len(affected)}): {affected}")
    print(f"mode={mode} shards={len(shards)}")
    out = os.environ.get("GITHUB_OUTPUT")
    if out:
        with open(out, "a") as fh:
            fh.write(f"mode={mode}\n")
            fh.write(f"affected={len(affected)}\n")
            fh.write("matrix=" + json.dumps({"include": shards}) + "\n")
    else:
        print(json.dumps({"mode": mode, "affected": len(affected),
                          "matrix": {"include": shards}}))
    return 0


if __name__ == "__main__":
    sys.exit(main())
