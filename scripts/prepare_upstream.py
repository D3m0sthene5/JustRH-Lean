"""Reproduce the upstream Lean modules used for Paper 1."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
REPO = "https://github.com/leanprover-community/riemann-hypothesis.git"
REV = "40e56bab026552e089d7afcfeff08d2defb9c005"
OUTPUT = ROOT / "JustRHLean/Upstream"
MANIFEST = Path(__file__).with_name("upstream.json")


def adapt(source, changes):
    lines = source.decode("utf-8").split("\n")
    last_import = -1
    for i, line in enumerate(lines):
        if re.match(r"\s*import\s", line):
            last_import = i
            lines[i] = re.sub(r"^(\s*import\s+)(Formalism\.|Development\.)", r"\1JustRHLean.Upstream.\2", line)
    lines.insert(last_import + 1, "\nset_option maxHeartbeats 4000000")
    lines = "\n".join(lines).splitlines(keepends=True)
    # Each edit uses line numbers in the mechanically adapted source.
    for start, count, replacement in reversed(changes):
        lines[start:start + count] = replacement
    return "".join(lines).encode("utf-8")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source", type=Path, help="local upstream src directory containing Formalism and Development")
    args = parser.parse_args()
    modules = json.loads(MANIFEST.read_text())
    pending = []
    for name, record in modules.items():
        path = OUTPUT / name
        if path.is_file() and hashlib.sha256(path.read_bytes()).hexdigest() == record["result"]:
            continue
        if path.exists():
            parser.exit(1, f"Local changes in {path}. Move the file aside before rebuilding it.\n")
        pending.append(name)
    if not pending:
        print(f"Verified {len(modules)} upstream modules.")
        return
    with tempfile.TemporaryDirectory() as temp:
        if args.source is None:
            subprocess.run(["git", "init", "--bare", "--quiet", temp], check=True)
            subprocess.run(["git", "-C", temp, "fetch", "--quiet", "--depth=1", REPO, REV], check=True)
        for name in pending:
            if args.source is None:
                source = subprocess.check_output(["git", "-C", temp, "show", f"{REV}:src/{name}"])
            else:
                source = (args.source / name).read_bytes()
            record = modules[name]
            if hashlib.sha256(source).hexdigest() != record["source"]:
                parser.exit(1, f"Unexpected upstream source for {name}.\n")
            data = adapt(source, record.get("edits", []))
            if hashlib.sha256(data).hexdigest() != record["result"]:
                parser.exit(1, f"Adapted source differs from the checked file for {name}.\n")
            path = OUTPUT / name
            path.parent.mkdir(parents=True, exist_ok=True)
            with tempfile.NamedTemporaryFile(dir=path.parent, delete=False) as output:
                output.write(data)
            Path(output.name).replace(path)
    print(f"Verified {len(modules)} upstream modules.")


if __name__ == "__main__":
    main()
