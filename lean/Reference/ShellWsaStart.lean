import Init

namespace Libp2p.ShellWsaStart

abbrev Word := BitVec 64
abbrev word := BitVec.ofNat 64

structure Startup where
  version : BitVec 16
  data : Word
  bytes : Nat
  deriving DecidableEq

/-- The request is fixed before Winsock returns any result. -/
def request (data : Word) : Startup := ⟨0x0202, data, 408⟩

structure Result where
  status : Word
  started : Word
  references : Nat
  deriving DecidableEq

/-- One successful WSAStartup acquires one reference for this fresh context.
    All nonzero native results leave the process count and context unchanged. -/
def reference (references : Nat) (rc : BitVec 32) : Result :=
  if rc = 0 then ⟨0,1,references+1⟩ else ⟨8,0,references⟩

end Libp2p.ShellWsaStart
