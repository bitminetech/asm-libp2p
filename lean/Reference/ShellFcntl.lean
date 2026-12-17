import Init

namespace Libp2p.ShellFcntl

abbrev Word := BitVec 64
abbrev word := BitVec.ofNat 64

structure Request where
  descriptor : Word
  command : Word
  value : Word
  deriving DecidableEq

def request (fd cmd arg : Word) : Request := ⟨fd,cmd,arg⟩

/-- Operations used by the Darwin socket owner. -/
def Setter (op : Request) : Prop :=
  (op.command = 4 ∧ op.value = 4) ∨ (op.command = 2 ∧ op.value = 1)

structure Flags where
  nonblock : Bool
  closeOnExec : Bool
  deriving DecidableEq

structure Result where
  result : Word
  flags : Flags
  error : Option (BitVec 32)
  deriving DecidableEq

def reference (op : Request) (prior : Flags) (rc err : BitVec 32) : Result :=
  let flags := if rc ≠ 0 then prior else if op.command = 4 then
    {prior with nonblock := true} else {prior with closeOnExec := true}
  ⟨rc.setWidth 64,flags,if rc = 0 then none else some err⟩

end Libp2p.ShellFcntl
