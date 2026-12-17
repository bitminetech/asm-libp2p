import Reference.ShellPrepare

open Libp2p.ShellPrepare

def simulate (fd : Word) (fail : Nat) (err : Code) : Nat → Conversation → Option (Nat × Result)
  | n, .done r => some (n,r)
  | 0, .issue (.control ⟨x,4,4⟩) k =>
    if x != fd then none else simulate fd fail err 1 (k (if fail = 0 then 0xffffffff else 0) err)
  | 1, .issue (.control ⟨x,2,1⟩) k =>
    if x != fd then none else simulate fd fail err 2 (k (if fail = 1 then 0xffffffff else 0) err)
  | 2, .issue (.setNoSigpipe x) k =>
    if x != fd then none else simulate fd fail err 3 (k (if fail = 2 then 0xffffffff else 0) err)
  | _,_ => none
termination_by n _ => 3-n

def main : IO Unit := do
  let mut count := 0
  for fd in [0,1,2,1024,0x7fffffff,0xffffffff] do
    for err in [1,4,9,22,42,0xffffffff] do
      for initial in [:8] do
        let nb := initial.testBit 0
        let ce := initial.testBit 1
        let ns := initial.testBit 2
        for fail in [:4] do
          let old : Options := ⟨⟨nb,ce⟩,ns⟩
          let flags : Options := ⟨⟨nb || fail > 0, ce || fail > 1⟩,ns || fail > 2⟩
          let ans : Result := ⟨if fail < 3 then 0xffffffff else 0,flags,if fail < 3 then some err else none⟩
          unless simulate fd fail err 0 (reference fd old) = some (min (fail+1) 3,ans) do
            throw (IO.userError "Failed Darwin socket preparation case")
          count := count + 1
  IO.println s!"ShellPrepare Lean reference passed {count} cases"
