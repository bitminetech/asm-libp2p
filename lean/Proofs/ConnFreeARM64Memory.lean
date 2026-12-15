import Proofs.ConnFreeARM64Segments
import Proofs.ConnFreeFields
import Proofs.HeapFreeARM64Equal

namespace Libp2p.ConnFree.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 10000000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}

theorem image_transport {base : Word} {m n : Memory} (image : HasImage base m)
    (equal : ∀ j : Fin (4 * words.length),
      n.cells (base + BitVec.ofNat 64 j.val) = m.cells (base + BitVec.ofNat 64 j.val)) :
    HasImage base n := by
  intro i
  obtain ⟨alignment, execute, bytes⟩ := image i
  have cell (j : Fin 4) :
      n.cells (base + BitVec.ofNat 64 (4 * i.val) + BitVec.ofNat 64 j.val) =
      m.cells (base + BitVec.ofNat 64 (4 * i.val) + BitVec.ofNat 64 j.val) := by
    simpa only [BitVec.ofNat_add, BitVec.add_assoc] using equal ⟨4 * i.val + j.val, by omega⟩
  have h0 := cell 0
  have h1 := cell 1
  have h2 := cell 2
  have h3 := cell 3
  change n.cells (_ + 0#64) = m.cells (_ + 0#64) at h0
  change n.cells (_ + 1#64) = m.cells (_ + 1#64) at h1
  change n.cells (_ + 2#64) = m.cells (_ + 2#64) at h2
  change n.cells (_ + 3#64) = m.cells (_ + 3#64) at h3
  simp only [BitVec.add_zero, BitVec.add_assoc] at h0 h1 h2 h3
  exact ⟨alignment,
    by simpa [Memory.canExec, Memory.allPerm, Memory.perm, Memory.rawPerm, BitVec.add_assoc, h0, h1, h2, h3] using execute,
    by simpa [Memory.read32, Memory.read8, BitVec.add_assoc, h0, h1, h2, h3] using bytes⟩




theorem byte {P : Word → Prop} (h : Stable P m n) {p : Word} {v : BitVec 8}
    (fits : P p) : Stable P m (n.write8 p v) := by
  refine ⟨fun a => (write8_perm _ _ _ _).trans (h.1 _),
    fun a k ha => PeerEvict.ARM64.writeByteReadable _ _ _ (h.2.1 a k ha),
    fun a k => by simp only [Memory.canWrite,write8_allPerm]; exact h.2.2.1 a k,?_⟩
  intro a ha
  exact (PeerEvict.ARM64.cellByteWrite n p a v (fun eq => ha (eq.symm ▸ fits))).trans (h.2.2.2 a ha)

theorem flag {P : Word → Prop} (h : Stable P m n) {p : Word}
    (fits : ∀ a, Contains p 4 a → P a) : Stable P m (zero32 n p) := by
  unfold zero32 Memory.write32
  apply byte
  · apply byte
    · apply byte
      · apply byte h
        exact fits _ ⟨0,by simp⟩
      exact fits _ ⟨1,rfl⟩
    exact fits _ ⟨2,rfl⟩
  exact fits _ ⟨3,rfl⟩

theorem widen {P Q : Word → Prop} (h : Stable P m n) (sub : ∀ a, P a → Q a) : Stable Q m n :=
  ⟨h.1,h.2.1,h.2.2.1,fun a ha => h.2.2.2 a (fun hp => ha (sub a hp))⟩

theorem thenWrite {P : Word → Prop} {o : Memory} (h : Stable P m n) (g : Stable P n o) : Stable P m o :=
  ⟨fun a => (g.1 a).trans (h.1 a),fun a k ha => g.2.1 _ _ (h.2.1 a k ha),
    fun a k => (g.2.2.1 a k).trans (h.2.2.1 a k),
    fun a ha => (g.2.2.2 a ha).trans (h.2.2.2 a ha)⟩

theorem frameWord {a : Word} (s : State) (i : Nat) (h : i+8 ≤ 32)
    (ha : Contains (frame s+word i) 8 a) : localBytes s a := subrange i h ha

theorem stateWord {a : Word} {i : Nat} (h : HeapFree.Slot q.heap i)
    (ha : Contains (ptr s+word i) 8 a) : stateBytes s q a := subrange i h.2 ha

def pending (s : State) (q : Request) := Contains (record (ptr s) q) 1680
def edited (s : State) (q : Request) (a : Word) := localBytes s a ∨ pending s q a

theorem within (v : Valid q) (a : Word) (h : edited s q a) : owned s q a := by
  have := v.limit
  exact h.imp_right (subrange q.slot (by unfold HeapFree.Request.extent; omega))

theorem spilled (s : State) : Stable (localBytes s) s.mem (spills s) :=
  ((Stable.refl _ _).word (fun _ h => frameWord s 0 (by decide) (by simpa [word,HeapFree.word] using h))).word
    (fun _ h => frameWord s 8 (by decide) h)

def charged (s : State) (q : Request) (a : Word) :=
  edited s q a ∨ Contains (ptr s+1584) 8 a

theorem withinAll (v : Valid q) (a : Word) (h : charged s q a) : owned s q a :=
  h.elim (within v a) (fun x => .inr (stateWord (countSlot v) x))

theorem clearOk (s : State) (q : Request) : Stable (edited s q) s.mem (cleared s q) := by
  apply flag
  · apply Stable.word (widen (spilled s) (fun _ h => .inl h))
    exact fun _ h => .inr (subrange 128 (by decide) h)
  exact fun _ h => .inr (subrange 4 (by decide) h)

theorem countedOk (s : State) (q : Request) : Stable (charged s q) s.mem (counted s q) :=
  (widen (clearOk s q) (Q := charged s q) (fun _ x => .inl x)).word (fun _ h => .inr h)

theorem savedOk (s : State) (q : Request) : Stable (charged s q) s.mem (saved s q) :=
  (countedOk s q).word (fun _ h => .inl (.inl (frameWord s 16 (by decide) h)))

theorem liveRead (e : CallBoundary b s q) : (cleared s q).read64 (ptr s+1584) = word q.live := by
  refine ((clearOk s q).read64 ?_).trans e.fields.2.2.1
  rintro i hi (l|⟨j,eq⟩)
  · exact e.disjoint _ (stateWord (countSlot e.valid) ⟨⟨i,hi⟩,rfl⟩) l
  have := e.valid.lower
  have := e.valid.limit
  have z := e.valid.heap.extent
  unfold HeapFree.Request.extent at z
  unfold PeerEvict.ARM64.address record word HeapFree.word at eq
  bv_omega

theorem loaded (e : CallBoundary b s q) (h : Stable (owned s q) s.mem n) : HasImage b n :=
  image_transport e.code fun j => h.2.2.2 _ fun a => (e.separate _ a).1 ⟨j,rfl⟩

theorem heapInput (e : CallBoundary b s q) :
    HeapFree.Inputs (saved s q).read64 (ptr s) (frame s+16) q.heap := by
  refine ⟨readWordWrite _ _ _,?_⟩
  intro x hx
  refine ((savedOk s q).read64 ?_).trans (e.fields.2.2.2 _ hx)
  rintro i hi ((l|⟨j,hj⟩)|⟨j,hj⟩)
  · exact e.disjoint _ (stateWord (HeapFree.totalSlots e.valid.heap x hx) ⟨⟨i,hi⟩,rfl⟩) l
  · exact fieldApart e.valid hx (ptr s) hi j.isLt hj
  exact HeapFree.apartWords e.valid.heap (HeapFree.totalSlots e.valid.heap x hx)
    (countSlot e.valid) (countApart e.valid hx) (ptr s) hi j.isLt hj

theorem alignment (e : CallBoundary b s q) : (frame s).toNat % 16 = 0 ∧
    (frame s+16).toNat % 8 = 0 ∧ (frame s+16).toNat + 8 ≤ 2^64 := by
  have := e.stackAlignment
  have := e.stackExtent
  unfold frame
  bv_omega

end Libp2p.ConnFree.ARM64
