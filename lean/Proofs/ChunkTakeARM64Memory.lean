import Proofs.ChunkTakeARM64Segments
import Proofs.ChunkTakeFields
import Proofs.HeapFreeARM64Equal

namespace Libp2p.ChunkTake.ARM64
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

theorem cellBytes {a x : Word} (h : Cell (ptr s) q x) (ha : Contains x 8 a) :
    stateBytes s q a := by
  obtain ⟨i,si,rfl⟩ := h
  exact stateWord si ha

theorem grantCell (e : CallBoundary b s q) {x : Word} (h : Cell (ptr s) q x) :
    s.mem.canRead x 8 = true ∧ s.mem.canWrite x 8 = true := by
  obtain ⟨i,si,rfl⟩ := h
  exact e.rights _ si

theorem spilled (s : State) : Stable (localBytes s) s.mem (spills s) :=
  ((Stable.refl _ _).word (fun _ h => frameWord s 0 (by decide) (by simpa [word,HeapFree.word] using h))).word
    (fun _ h => frameWord s 8 (by decide) h)

theorem loaded (e : CallBoundary b s q) (h : Stable (owned s q) s.mem n) : HasImage b n :=
  image_transport e.code fun j => h.2.2.2 _ fun a => (e.separate _ a).1 ⟨j,rfl⟩

theorem alignment (e : CallBoundary b s q) : (frame s).toNat % 16 = 0 ∧
    (frame s+16).toNat % 8 = 0 ∧ (frame s+16).toNat + 8 ≤ 2^64 := by
  have := e.stackAlignment
  have := e.stackExtent
  unfold frame
  bv_omega

theorem byteStable {m n : Memory} {P : Word → Prop} (h : Stable P m n)
    {a : Word} (ha : P a) (x : Byte) : Stable P m (n.write8 a x) := by
  refine ⟨fun p => (write8_perm _ _ _ _).trans (h.1 p),
    fun _ _ r => PeerEvict.ARM64.writeByteReadable _ _ _ (h.2.1 _ _ r),
    fun p k => by rw [← h.2.2.1]; simp only [Memory.canWrite,write8_allPerm],?_⟩
  exact fun p out => (PeerEvict.ARM64.cellByteWrite n a p x (fun e => out (e.symm ▸ ha))).trans (h.2.2.2 _ out)



def working (s : State) (q : Request) (a : Word) := localBytes s a ∨ transport s q a
def revised (s : State) (q : Request) (a : Word) :=
  working s q a ∨ Contains ((arg s)+8) 8 a ∨ Edited (ptr s) q a

theorem workOwned (a : Word) (h : working s q a) : owned s q a :=
  h.elim Or.inl (fun ht => .inr (.inr (.inr ht)))

theorem within (e : CallBoundary b s q) (a : Word) (h : revised s q a) : owned s q a := by
  rcases h with w|r|ch
  · exact workOwned a w
  · exact .inr (.inr (.inl r))
  obtain ⟨i,si,hp,_⟩ := editedSlot e.valid ch
  exact .inr (.inl (stateWord si hp))

theorem workOutside (e : CallBoundary b s q) (a : Word) (h : stateBytes s q a) : ¬working s q a :=
  fun w => w.elim (e.disjoint _ h) (fun t => (e.apart _ t).1 h)

theorem copyStable {P : Word → Prop} {m n : Memory}
    (h : Stable P m n) (read : Word → Byte) (src dst : Word) (len : Nat)
    (fit : ∀ j < len, P (dst + word j)) :
    Stable P m (copy read Memory.write8 src dst n len) := by
  induction len generalizing src dst n with
  | zero => exact h
  | succ k ih =>
    apply ih (byteStable h (by simpa [word,HeapFree.word] using fit 0 (by omega)) (read src))
    intro j hj
    simpa [word,HeapFree.word,BitVec.ofNat_add,BitVec.add_assoc] using fit (1+j) (by omega)

theorem copiedOk (s : State) (q : Request) : Stable (working s q) s.mem (copied s q) := by
  apply copyStable
  · exact widen (spilled s) (fun _ h => .inl h)
  · exact fun i hi => .inr ⟨⟨i,hi⟩,rfl⟩

theorem updatedOk (s : State) (q : Request) : Stable (revised s q) s.mem (updated s q) := by
  unfold updated advance
  apply Stable.word
  · apply Stable.word
    · apply Stable.word
      · exact widen (copiedOk s q) (fun _ h => .inl h)
      · exact fun _ h => .inr (.inl h)
    · exact fun _ h => .inr (.inr (.inl h))
  · exact fun _ h => .inr (.inr (.inr (.inl h)))

theorem detachedOk (s : State) (q : Request) : Stable (revised s q) s.mem (saved s q) := by
  unfold saved detach
  split
  · apply Stable.word
    · apply Stable.word (updatedOk s q)
      exact fun _ h => .inr (.inr (.inr (.inr (.inl h))))
    · exact fun _ h => .inr (.inr (.inr (.inr (.inr h))))
  · apply Stable.word (updatedOk s q)
    exact fun _ h => .inr (.inr (.inr (.inr (.inl h))))

theorem outside (e : CallBoundary b s q) (a : Word) (h : stateBytes s q a) (z : ¬Edited (ptr s) q a) :
    ¬revised s q a := fun t => t.elim (workOutside e _ h) (fun y => y.elim (e.unaliased a (.inr h)) z)

theorem savedOk (s : State) (q : Request) : Stable (revised s q) s.mem (saved s q) := detachedOk s q

theorem nextWord (e : CallBoundary b s q) :
    (updated s q).read64 (chunk (ptr s) q) = q.next := by
  refine ((updatedOk s q).read64 ?_).trans e.fields.next
  intro i hi
  have h := chunkCell e.valid (ptr s) 0 (by decide) (by decide)
  rw [show word 0 = 0#64 from rfl,BitVec.add_zero] at h
  exact outside e _ (cellBytes h ⟨⟨i,hi⟩,rfl⟩) (nextProtected e.valid ⟨⟨i,hi⟩,rfl⟩)
theorem heapInput (e : CallBoundary b s q) :
    HeapFree.Inputs (saved s q).read64 (ptr s) (arg s) q.heap := by
  constructor
  · exact ((savedOk s q).read64 (fun i hi h =>
      (e.separate _ (within e _ h)).2.2.1 ⟨⟨i,hi⟩,rfl⟩)).trans e.fields.heap.1
  intro x hx
  refine ((savedOk s q).read64 ?_).trans (e.fields.heap.2 x hx)
  intro i hi
  have st : stateBytes s q (PeerEvict.ARM64.address (ptr s + HeapFree.word x.1) i) :=
    stateWord (HeapFree.totalSlots e.valid.heap x hx) ⟨⟨i,hi⟩,rfl⟩
  obtain ⟨ne,lo⟩ := e.valid.metadata x hx
  exact outside e _ st (protectedSlot e.valid (HeapFree.totalSlots e.valid.heap x hx) lo ne
    ⟨⟨i,hi⟩,rfl⟩)

end Libp2p.ChunkTake.ARM64
