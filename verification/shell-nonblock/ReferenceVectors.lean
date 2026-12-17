import Reference.ShellNonblock

open Libp2p.ShellNonblock

def main : IO Unit := do
  let mut checks := 0
  for handle in [0,1,0x404,0xffffffff,0x100000001,0x8000000000000000,0xffffffffffffffff] do
    unless request handle = ⟨handle,0x8004667e,1⟩ do
      throw (IO.userError "Incorrect socket or FIONBIO request")
    for prior in [true,false] do
      for err in [0,10093,10036,10050,10004,10038,10022,0xffffffff] do
        unless reference prior 0 err = ⟨0,true,none⟩ do
          throw (IO.userError "Successful request did not set nonblocking mode")
        checks := checks + 1
        for rc in [1,0x80000000,0xffffffff] do
          unless reference prior rc err = ⟨8,prior,some err⟩ do
            throw (IO.userError "Failed request committed the mode or lost the error")
          checks := checks + 1
  IO.println s!"ShellNonblock Lean reference passed {checks} cases"
