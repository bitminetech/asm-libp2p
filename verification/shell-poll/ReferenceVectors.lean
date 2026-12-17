import Reference.ShellPollWindows

open Libp2p.ShellPollWindows

def main : IO Unit := do
  let mut checks := 0
  for ms in [0,1,2,999,1000,0x7fffffff] do
    for count in [0,1,2,7,16,31,65,255] do
      let op := request 0x100000008 (word count) ms
      for n in [0,count/2,count] do
        let load := fun p : Word =>
          if (p-op.array).toNat / 16 < n then 0xdead00010000#64 else 0xbeef000000ff#64
        unless reported op load = n do
          throw (IO.userError "Incorrect response count")
        unless reference op (BitVec.ofNat 32 n) = ⟨word n,none⟩ do
          throw (IO.userError "Unexpected fallback or incorrect ready output")
        checks := checks + 1
      unless reference op 0xffffffff = ⟨0,some ms⟩ do
        throw (IO.userError "Native failure did not request the original timeout")
      checks := checks + 1
  IO.println s!"ShellPollWindows Lean reference passed {checks} cases"
