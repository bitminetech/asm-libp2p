import Lean

open Lean

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let roots := args.toArray.map fun module => { module := module.toName }
  let env ← importModules roots {} (loadExts := false)
  for module in env.header.moduleNames do
    if module.toString.startsWith "Proofs.NoiseNonce" && module.toString.endsWith "Equal" then
      throw (IO.userError s!"unexpected candidate provider in reviewed closure: {module}")
  IO.println s!"EXPECTED IMPORTS PASS {env.header.moduleNames.size} reviewed modules"
