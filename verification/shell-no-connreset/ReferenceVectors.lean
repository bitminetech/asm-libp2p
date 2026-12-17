import Reference.ShellNoConnreset

open Libp2p.ShellNoConnreset

def main : IO Unit := do
  let mut checks := 0
  for handle in [0,1,0x404,0xffffffff,0x100000001,0x8000000000000000,0xffffffffffffffff] do
    unless request handle = ⟨handle,0x9800000c,0⟩ do
      throw (IO.userError "Incorrect socket or SIO_UDP_CONNRESET request")
    for prior in [true,false] do
      for err in [0,10093,10036,10050,10004,10038,10022,0xffffffff] do
        unless reference prior 0 err = ⟨0,false,none⟩ do
          throw (IO.userError "Successful request did not suppress reporting")
        checks := checks + 1
        for rc in [1,0x80000000,0xffffffff] do
          unless reference prior rc err = ⟨8,prior,some err⟩ do
            throw (IO.userError "Failed request committed the mode or lost the error")
          checks := checks + 1
  IO.println s!"ShellNoConnreset Lean reference passed {checks} cases"
