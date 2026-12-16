import Proofs.GSPushARM64Segments
import Proofs.GSPushFields
import Proofs.HeapFreeARM64Equal

namespace Libp2p.GSPush.ARM64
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

def temporary (s : State) (a : Word) := localBytes s a ∨ Contains (arg s+8) 8 a

theorem savedOk (s : State) : Stable (temporary s) s.mem (saved s) :=
  (widen (spilled s) (Q := temporary s) (fun _ x => .inl x)).word (fun _ x => .inr x)

theorem within (a : Word) (h : temporary s a) : owned s q a := h.imp_right Or.inr

theorem spillRead (e : CallBoundary b s q) {x : Word} (h : Cell (ptr s) q x) :
    (spills s).read64 x = s.mem.read64 x :=
  (spilled s).read64 (fun i hi => e.disjoint _ (cellBytes h ⟨⟨i,hi⟩,rfl⟩))

theorem loaded (e : CallBoundary b s q) (h : Stable (owned s q) s.mem n) : HasImage b n :=
  image_transport e.code fun j => h.2.2.2 _ fun a => (e.separate _ a).1 ⟨j,rfl⟩

theorem heapInput (e : CallBoundary b s q) :
    HeapFree.Inputs (saved s).read64 (ptr s) (arg s) q.heap := by
  constructor
  · exact ((savedOk s).read64 (fun i hi h =>
      (e.separate _ (within _ h)).2.2.1 ⟨⟨i,hi⟩,rfl⟩)).trans e.fields.heap.1
  intro x hx
  refine ((savedOk s).read64 ?_).trans (e.fields.heap.2 x hx)
  intro i hi
  have st : stateBytes s q (PeerEvict.ARM64.address (ptr s + HeapFree.word x.1) i) :=
    stateWord (HeapFree.totalSlots e.valid.heap x hx) ⟨⟨i,hi⟩,rfl⟩
  exact fun h => h.elim (e.disjoint _ st) (e.unaliased _ (.inr st))

theorem alignment (e : CallBoundary b s q) : (frame s).toNat % 16 = 0 ∧
    (frame s+16).toNat % 8 = 0 ∧ (frame s+16).toNat + 8 ≤ 2^64 := by
  have := e.stackAlignment
  have := e.stackExtent
  unfold frame
  bv_omega

end Libp2p.GSPush.ARM64
