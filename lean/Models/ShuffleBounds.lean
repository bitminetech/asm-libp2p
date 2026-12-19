import Models.ShuffleGeometry
import Models.RandomBelowBounds

namespace Libp2p.Shuffle

def Within (q : Layout) (a : Crypto.ARM64.Imported.DataAccess) : Prop :=
  (∃ k : Nat, k + a.bytes ≤ 48 ∧ a.address = q.sp + word k) ∨
  (a.write = false ∧ ∃ k : Nat, k + a.bytes ≤ 16 ∧ a.address = q.rangePtr + word k) ∨
  (a.bytes = 4 ∧ ∃ i, i < q.count ∧ a.address = q.addr i) ∨
  (a.write = true ∧ a.bytes = 8 ∧ a.address = q.inner.pack + word 40 ∧ 48 ≤ q.inner.size)

def SamePlacement (q r : Layout) :=
  q.sp = r.sp ∧ q.rangePtr = r.rangePtr ∧ q.dataPtr = r.dataPtr ∧ q.first = r.first ∧
  q.count = r.count ∧ RandomBelow.SamePlacement q.inner r.inner

def Disclosed (q r : Layout) (m t : Arm64.Memory) :=
  ∀ i, i < q.count → order (q.key m) (q.counter m) q.count i =
    order (r.key t) (r.counter t) r.count i

end Libp2p.Shuffle
