import Init
namespace Libp2p.ShellNoConnreset

abbrev Word := BitVec 64
abbrev word := BitVec.ofNat 64

structure Request where
  socket : Word
  command : Word
  mode : Word
  deriving DecidableEq

def request (socket : Word) : Request := ⟨socket,0x9800000c,0⟩

structure Result where
  status : Word
  reportUnreachable : Bool
  error : Option (BitVec 32)
  deriving DecidableEq

/-- A failed request leaves the reporting policy unchanged. The caller
    treats suppression as best effort. -/
def reference (prior : Bool) (rc err : BitVec 32) : Result :=
  if rc = 0 then ⟨0,false,none⟩ else ⟨8,prior,some err⟩

end Libp2p.ShellNoConnreset
