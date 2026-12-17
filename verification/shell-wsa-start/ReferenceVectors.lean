import Reference.ShellWsaStart

open Libp2p.ShellWsaStart

def main : IO Unit := do
  let mut checks := 0
  for addr in [0x1000,0x7fff0000,0x100000008] do
    unless request addr = ⟨514,addr,408⟩ do
      throw (IO.userError "Incorrect Winsock version or WSADATA extent")
    for refs in [0,1,2,65535] do
      unless reference refs 0 = ⟨0,1,refs+1⟩ do
        throw (IO.userError "Successful startup must acquire a reference")
      checks := checks + 1
      for err in [10091,10092,10036,10067,10014,1,0x80000000,0xffffffff] do
        unless reference refs err = ⟨8,0,refs⟩ do
          throw (IO.userError "Startup failure changed the context or outstanding references")
        checks := checks + 1
  IO.println s!"ShellWsaStart Lean reference passed {checks} cases"
