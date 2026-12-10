import Lean

open Lean

def main (args : List String) : IO Unit := do
  let [expected] := args | throw (IO.userError "usage: CheckExpected EXPECTED_MODULE")
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := expected.toName}] {} (loadExts := false)
  for isa in ["ARM64", "X86_64", "RISCV64"] do
    let provider := ("Proofs.Observed" ++ isa ++ "Equal").toName
    let theoremName := ("Libp2p.Observed." ++ isa ++ ".equal").toName
    if (env.getModuleIdx? provider).isSome || (env.find? theoremName).isSome then
      throw (IO.userError s!"reviewed requirements import or define the candidate theorem: {theoremName}")
  IO.println s!"EXPECTED PROVIDER EXCLUSION PASS {expected}"
