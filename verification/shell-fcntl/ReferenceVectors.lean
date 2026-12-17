import Reference.ShellFcntl

open Libp2p.ShellFcntl

def main : IO Unit := do
  let mut checks := 0
  for fd in [0,1,2,31,255,0x7fffffff,0xffffffff] do
    for nb in [true,false] do
      for ce in [true,false] do
        for pair in [(4,4),(2,1)] do
          let op := request fd pair.1 pair.2
          for err in [1,4,9,13,22,35,0xffffffff] do
            let success := reference op ⟨nb,ce⟩ 0 err
            let expected : Flags := if pair.1 = 4 then ⟨true,ce⟩ else ⟨nb,true⟩
            unless success.result = 0 && success.flags = expected && success.error = none do
              throw (IO.userError "Unexpected flags on success")
            let fail := reference op ⟨nb,ce⟩ 0xffffffff err
            unless fail.result = 0xffffffff && fail.flags = ⟨nb,ce⟩ && fail.error = some err do
              throw (IO.userError "Incorrect native error or flags")
            checks := checks + 2
  IO.println s!"ShellFcntl Lean reference passed {checks} cases"
