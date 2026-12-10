"""Build the pinned multiaddr reference with Lean 4.29.1-compatible imports."""
import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("--lean", default="lean")
    args = parser.parse_args()
    checker_root = Path(__file__).resolve().parent
    source_root = checker_root / "lean"
    project_lean = checker_root.parents[1] / "lean"
    output = args.output.resolve()
    output.mkdir(exist_ok=True, parents=True)
    compiled = set()

    def compile_module(module, root, work):
        if module in compiled:
            return
        relative = Path(*module.split("."))
        source = (root / relative).with_suffix(".lean")
        imports = re.findall(r"^import ([\w.]+)$", source.read_text(), re.M)
        if root == source_root / "Imports":
            if module in {"Bytes.Model", "Bytes.Take", "Multiformats.Cid",
                          "Multiformats.ComponentWire", "Multiformats.SequenceWire",
                          "Multiformats.Multiaddr.Core"}:
                imports.append("Compat.Lean429")
            for name in imports:
                dep = source_root if name.startswith("Compat.") else root
                if dep.joinpath(*name.split(".")).with_suffix(".lean").is_file():
                    compile_module(name, dep, work)
        setup = work / "setup.json"
        setup.write_text(json.dumps({
            "name": module, "isModule": False, "importArts": {},
            "dynlibs": [], "plugins": [], "options": {},
            "imports": [{"module": name, "importAll": False, "isExported": False, "isMeta": False}
                        for name in ("Init", *imports)],
        }))
        artifact = (output / relative).with_suffix(".olean")
        artifact.parent.mkdir(exist_ok=True, parents=True)
        subprocess.run([args.lean, f"--root={root}", f"--setup={setup}",
                        "-DwarningAsError=true", "-o", artifact, source],
                       check=True, env=dict(os.environ, LEAN_PATH=str(output)))
        compiled.add(module)

    with tempfile.TemporaryDirectory(prefix="observed-reference-") as tmp:
        work = Path(tmp)
        compile_module("Multiformats.Multiaddr.Binary", source_root / "Imports", work)
        compile_module("Reference.Observed", project_lean, work)
        audit = work / "Audit.lean"
        audit.write_text("import Reference.Observed\n"
                         "#print axioms Libp2p.Observed.wire_eq_toBytes\n")
        subprocess.run([args.lean, audit], check=True,
                       env=dict(os.environ, LEAN_PATH=str(output)))


if __name__ == "__main__":
    main()
