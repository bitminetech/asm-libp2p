import Init
namespace Libp2p.ShellNonblock

abbrev Word := BitVec 64
abbrev word := BitVec.ofNat 64

structure Request where
  socket : Word
  command : Word
  mode : Word
  deriving DecidableEq

def request (socket : Word) : Request := ⟨socket,0x8004667e,1⟩

structure Result where
  status : Word
  nonblocking : Bool
  error : Option (BitVec 32)
  deriving DecidableEq

/-- A failed request does not commit a mode change. Last error is read by
    the socket owner before it closes the socket. -/
def reference (prior : Bool) (rc err : BitVec 32) : Result :=
  if rc = 0 then ⟨0,true,none⟩ else ⟨8,prior,some err⟩

end Libp2p.ShellNonblock
