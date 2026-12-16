import Reference.HeapFree
import Reference.GsReady
import Reference.StreamAt

namespace Libp2p.GSPush

abbrev Word := HeapFree.Word
abbrev word := HeapFree.word

structure Request where
  heap : HeapFree.Request
  peer : Nat
  tag : Word
  flags : Word
  outbound : Word
  table : Nat
  queued : Word
  limit : Word
  tail : Word
  length : Word

def record (p : Word) (q : Request) := p + word q.peer
def slot (q : Request) := StreamAt.slotOffset q.table q.outbound.toNat
def stream (p : Word) (q : Request) := p + word (slot q)
def chunk (p : Word) (q : Request) := p + q.heap.offset
def link (p : Word) (q : Request) :=
  if q.tail = -1 then stream p q + 88 else p + q.tail

/-- The high word of the peer tag is P_STATE. The low word is its generation. -/
def ready (q : Request) : Prop := q.tag >>> 32 = 1 ∧ q.flags &&& 2#64 ≠ 0 ∧ q.outbound ≠ -1
instance (q : Request) : Decidable (ready q) :=
  inferInstanceAs (Decidable (q.tag >>> 32 = 1 ∧ q.flags &&& 2#64 ≠ 0 ∧ q.outbound ≠ -1))

def accept (q : Request) : Prop := ready q ∧ q.queued ≤ q.limit
instance (q : Request) : Decidable (accept q) :=
  inferInstanceAs (Decidable (ready q ∧ q.queued ≤ q.limit))

theorem readiness (q : Request) : ready q ↔
    GsReady.reference (q.tag.extractLsb' 32 32) q.flags q.outbound = 1 := by
  have h : q.tag >>> 32 = 1 ↔ q.tag.extractLsb' 32 32 = 1 := by
    simp only [← BitVec.toNat_inj, BitVec.toNat_ushiftRight, BitVec.extractLsb'_toNat]
    change (q.tag.toNat >>> 32) = 1 ↔ (q.tag.toNat >>> 32) % 2^32 = 1
    have ht := q.tag.isLt
    simp only [Nat.shiftRight_eq_div_pow]
    omega
  unfold ready GsReady.reference
  rw [h, GsReady.flags_mask]
  cases q.flags.getLsbD 1 <;> simp

def enqueue {M : Type} (store : M → Word → Word → M) (p a : Word) (q : Request) (m : M) :=
  let linked := store m (link p q) q.heap.offset
  let attached := store linked (stream p q + 96) q.heap.offset
  store (store attached (stream p q + 104) (q.queued + q.length)) (a+8) 1

/-- The queue limit applies before appending the filled chunk. A declined
chunk is consumed by the allocator, with zero in the receipt word. -/
def reference {M : Type} (store : M → Word → Word → M)
    (marshal : M → M) (p a : Word) (q : Request) (m : M) :=
  if accept q then enqueue store p a q m else
    HeapFree.expected store p q.heap (marshal (store m (a+8) 0))

end Libp2p.GSPush
