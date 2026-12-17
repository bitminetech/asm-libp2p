import Reference.ShellWsaEnd

open Libp2p.ShellWsaEnd

def main : IO Unit := do
  let mut checks := 0
  for refs in [0,1,2,3,4,7,15,16,255,65535,65536,4294967295] do
    unless request 0 = .finish ∧ idle refs = ⟨0,0,refs⟩ do
      throw (IO.userError "Inactive context released a reference")
    unless request 1 = .cleanup ∧ reference (refs+1) 0 = ⟨0,0,refs⟩ do
      throw (IO.userError "Cleanup must release exactly one reference")
    checks := checks + 2
    for err in [10093,10036,10050,10004,10014,1,0x80000000,0xffffffff] do
      unless reference (refs+1) err = ⟨8,1,refs+1⟩ do
        throw (IO.userError "Cleanup failure changed the context or outstanding references")
      checks := checks + 1
  IO.println s!"ShellWsaEnd Lean reference passed {checks} cases"
