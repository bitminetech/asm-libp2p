import Reference.ShellConnEvent

namespace Libp2p.PendStatus

abbrev U64 := BitVec 64

structure Input where
  extent : Nat
  offset : Nat
  count : Nat
  handle : U64
  result : U64

def descriptor (q : Input) : ShellConnEvent.Request :=
  ⟨q.extent, q.offset, q.count, 17, q.handle, q.result⟩

def fits (q : Input) := decide (32 ≤ q.extent - (q.offset + q.count))

def status (q : Input) : U64 := if fits q then 0 else 1

/-- Reserve one MESSAGE_STATUS record at the old end, including the pending message handle. -/
def update {M : Type} (put : M → U64 → U64 → M) (state : U64) (q : Input) (before : M) : M :=
  if fits q then
    let p := state + BitVec.ofNat 64 (q.offset + q.count)
    let m := put before (state + 16) (BitVec.ofNat 64 (q.count + 32))
    put (put (put (put m p 32) (p + 8) 17) (p + 16) q.handle) (p + 24) q.result
  else before

def Refines : Prop :=
  ∀ (M : Type) (put : M → U64 → U64 → M) (state : U64) (q : Input) (before : M),
    ShellConnEvent.status (descriptor q) = status q ∧
    ShellConnEvent.appendRecord put state (descriptor q) before = update put state q before

end Libp2p.PendStatus
