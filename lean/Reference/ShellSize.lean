import Init

namespace Libp2p.ShellSize

/-- Public input words of the fixed 16-byte ShellParams buffer. Invalid words are allowed. -/
structure Params where
  capacity : BitVec 64
  buffer : BitVec 64
  deriving DecidableEq

/-- Failure has no output effect. Success contains the complete u64 output. -/
inductive Result where
  | invalidConfig
  | ok (size : Nat)
  deriving DecidableEq

def Result.status : Result → BitVec 64
  | .invalidConfig => 2
  | .ok _ => 0

def valid (params : Params) : Prop :=
  1 ≤ params.capacity.toNat ∧ params.capacity.toNat ≤ 65536 ∧
  4096 ≤ params.buffer.toNat ∧ params.buffer.toNat ≤ 1073741824

instance (params : Params) : Decidable (valid params) := by
  unfold valid
  infer_instance

/-- The largest native poll representation determines the allocation on every OS. -/
def contextBytes (capacity buffer : Nat) : Nat :=
  let fixedAndAccepted := 136 + 16 * 8
  let pollBytes := 16 * (4 + 4 + 16 + capacity)
  let entryBytes := 32 + 8 * ((buffer + 7) / 8)
  fixedAndAccepted + pollBytes + capacity * entryBytes

def reference (params : Params) : Result :=
  if valid params then .ok (contextBytes params.capacity.toNat params.buffer.toNat)
  else .invalidConfig

end Libp2p.ShellSize
