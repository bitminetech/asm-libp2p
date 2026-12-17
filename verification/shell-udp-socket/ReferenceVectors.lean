import Reference.ShellUdpSocket

open Libp2p.ShellUdpSocket

def simulate (fd : Word) (fail : Nat) (err : Code) : Nat → Libp2p.ShellPrepare.Conversation → Option (Nat × Libp2p.ShellPrepare.Result)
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
  for family in [0,2,23,30,65535,0xffffffff] do
    for fd in [0,1,2,1024,0x7fffffff,0xffffffff,0x100000001,0x7fffffffffffffff] do
      for err in ([1,4,9,22,42,10038,10047,0xffffffff] : List Code) do
        let expected : Outcome := ⟨0 - err.setWidth 64,.none⟩
        unless request .macos family = ⟨family,2,0⟩ ∧
            request .windows family = ⟨family,2,17⟩ ∧
            opened invalid err = .lookup none err ∧ captured none err = .done expected ∧
            opened fd err = .configure fd ∧ configured fd none = .done ⟨fd,.caller fd⟩ ∧
            configured fd (some err) = .lookup (some fd) err ∧
            captured (some fd) err = .close fd err ∧ closed err = .done expected do
          throw (IO.userError "wrong socket request or ownership transition")
        for fail in [:4] do
          let initial : Libp2p.ShellPrepare.Options := ⟨⟨false,false⟩,false⟩
          let flags : Libp2p.ShellPrepare.Options := ⟨⟨fail > 0,fail > 1⟩,fail > 2⟩
          let ans : Libp2p.ShellPrepare.Result :=
            ⟨if fail < 3 then 0xffffffff else 0,flags,if fail < 3 then some err else none⟩
          unless simulate fd fail err 0 (darwin fd initial) = some (min (fail+1) 3,ans) do
            throw (IO.userError "wrong socket preparation outcome")
          count := count + 1
        for rc in ([0,1,0x80000000,0xffffffff] : List Code) do
          let last := if rc = 0 then none else some err
          unless winsock rc err = ⟨if rc = 0 then 0 else 8,rc == 0,last⟩ do
            throw (IO.userError "wrong nonblocking outcome")
          unless suppression rc err = ⟨if rc = 0 then 0 else 8,rc != 0,last⟩ do
            throw (IO.userError "wrong UDP reporting policy")
          count := count + 1
  IO.println s!"ShellUdpSocket Lean reference passed {count} cases"
