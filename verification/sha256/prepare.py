"""Stage the independently pinned SHA-256 dependency for Lean 4.29.1."""
from hashlib import sha256
import json
from pathlib import Path
import re

HERE = Path(__file__).resolve().parent
SOURCE = HERE / "lean"
PROOF_REVISION = "8c7e8816e8c944af1466436bec37b45c7d4bf750"
ASSEMBLY_REVISION = "6df4597fa0c3584d5eef4f89cbc647797316853d"
ETHLIB_REVISION = "784bccaf1632af158cbe8fd7c056137cfd6c47b8"
MANIFEST_SHA256 = "dc25f193b8bf4772fb5d878d70c4188f7c14a0ceaebce4a0f762b36258c3584c"

# These imports supply only the Lean 4.29.1 tactics, standard-library facts
# and pointwise list relation needed by the indicated upstream modules.
SUPPORT = {
    "Models/RISCV64SailRun": "Option",
    "Proofs/X86_64/Fragments": "Option",
    "Proofs/ARM64/ImportedTailLoops": "Option",
    "Models/ARM64OwnedView": "Logical",
    "Proofs/X86_64/FeedForward": "Logical",
    "Proofs/ARM64/ImportedPermissionView": "Logical",
    "Proofs/ARM64/ImportedDynamicEnvironment": "Logical",
    "Proofs/ARM64/ImportedTraceRelation": "Ifs",
    "Proofs/ARM64/ImportedSerialContract": "Bounds",
}


def verify_sources():
    manifest = (HERE / "sources.json").read_bytes()
    if sha256(manifest).hexdigest() != MANIFEST_SHA256:
        raise ValueError("changed SHA-256 source manifest")
    expected = json.loads(manifest)
    actual = {str(p.relative_to(SOURCE)): sha256(p.read_bytes()).hexdigest()
              for p in SOURCE.rglob("*.lean") if p.is_file() and not p.is_symlink()}
    if actual != expected or any(p.is_symlink() for p in SOURCE.rglob("*")):
        raise ValueError("SHA-256 source closure differs from the reviewed dependency")
    deps = (HERE.parents[1] / "platform/deps.sh").read_text().splitlines()
    if [s for s in deps if s.startswith("crypto=")] != ["crypto=" + ASSEMBLY_REVISION]:
        raise ValueError("unexpected asm-crypto revision")
    return sorted(expected)


def stage(root):
    result = {}
    for path in verify_sources():
        module = path.removesuffix(".lean")
        body = (SOURCE / path).read_text()
        if module.startswith(("Proofs/", "Models/", "Reference/")):
            # Keep the two libraries' Proofs.Baseline modules distinct.
            body = re.sub(r"(?m)^((?:public )?import )((?:Models|Proofs|Reference)\.)",
                          r"\1UpstreamSHA.\2", body)
            body = re.sub(r"(?m)^import Mathlib.Tactic.(DSimpPercent|IntervalCases)$",
                          r"import SHACompat.\1", body)
            if module in SUPPORT:
                body = f"import SHACompat.{SUPPORT[module]}\n" + body
            if module in ("Proofs/ARM64/ImportedBlockFetch", "Proofs/ARM64/ImportedHashBodyFetch"):
                body = re.sub(r"(?m)^((?:import [^\n]+\n)+)",
                              r"\1\nset_option linter.unusedVariables false\n", body, count=1)
            if module == "Proofs/ARM64/ImportedTraceRelation":
                # Narrow simplification to the register-list hypothesis.
                old = "  all_goals try simp_all [RegistersAgree]\n"
                new = ("  all_goals try simp only [RegistersAgree, List.mem_cons, "
                       "List.not_mem_nil, or_false, forall_eq] at agree\n")
                if body.count(old) != 1:
                    raise ValueError("unexpected trace proof")
                body = body.replace(old, new)
            module = "UpstreamSHA/" + module
        out = root / (module + ".lean")
        out.parent.mkdir(parents=True, exist_ok=True)
        if not out.exists() or out.read_text() != body:
            out.write_text(body)
        result[module] = out
    return result
