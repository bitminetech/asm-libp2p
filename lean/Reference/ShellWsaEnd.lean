import Init

namespace Libp2p.ShellWsaEnd

abbrev Word := BitVec 64
abbrev word := BitVec.ofNat 64

inductive Action
  | finish
  | cleanup
  deriving DecidableEq

/-- Only a context holding a Winsock reference may request cleanup. -/
def request (started : Word) : Action :=
  if started = 0 then .finish else .cleanup

structure Result where
  status : Word
  started : Word
  references : Nat
  deriving DecidableEq

def idle (references : Nat) : Result := ⟨0,0,references⟩

def reference (references : Nat) (rc : BitVec 32) : Result :=
  if rc = 0 then ⟨0,0,references-1⟩ else ⟨8,1,references⟩

end Libp2p.ShellWsaEnd
