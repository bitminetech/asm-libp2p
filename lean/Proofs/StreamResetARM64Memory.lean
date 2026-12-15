import Proofs.StreamResetARM64Segments
import Proofs.StreamResetView
import Proofs.HeapFreeARM64Equal

namespace Libp2p.StreamReset.ARM64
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

theorem frameWord {a : Word} (s : State) (i : Nat) (h : i+8 ≤ 48)
    (ha : Contains (frame s+word i) 8 a) : localBytes s a := subrange i h ha

theorem stateWord {a : Word} {i : Nat} (h : HeapFree.Slot q.heap i)
    (ha : Contains (ptr s+word i) 8 a) : stateBytes s q a := subrange i h.2 ha

def dirty (s : State) (q : Request) (a : Word) := stateBytes s q a ∨ Contains (frame s+24) 8 a

theorem within (s : State) (q : Request) (a : Word) (h : dirty s q a) : owned s q a :=
  h.elim Or.inr (fun z => .inl (frameWord s 24 (by decide) z))

def pair (s : State) := (s.mem.write64 (frame s) (s.readReg64 .x29)).write64 (frame s+8) (s.readReg64 .lr)

theorem paired (s : State) : Stable (localBytes s) s.mem (pair s) :=
  ((Stable.refl _ _).word (fun _ h => frameWord s 0 (by decide) (by simpa [word,HeapFree.word] using h))).word
    (fun _ h => frameWord s 8 (by decide) h)
theorem initialStable (s : State) : Stable (localBytes s) s.mem (initialFrame s) :=
  (paired s).word (fun _ h => frameWord s 16 (by decide) h)

theorem spilled (s : State) (q : Request) : Stable (localBytes s) s.mem (spills s q) :=
  (initialStable s).word (fun _ h => frameWord s 32 (by decide) h)

theorem stateField (s : State) (v : Valid q) (i : Nat) (a : i % 8 = 0) (l : i ≤ 104) {x : Word}
    (h : Contains (record (ptr s) q+word i) 8 x) : stateBytes s q x := by
  rw [←fieldAddr] at h
  exact stateWord (fieldSlot v i a l) h

theorem fieldRights (e : CallBoundary b s q) (i : Nat) (a : i % 8 = 0) (l : i ≤ 104) :
    s.mem.canRead (record (ptr s) q+word i) 8 = true ∧ s.mem.canWrite (record (ptr s) q+word i) 8 = true := by
  rw [←fieldAddr]
  exact e.rights _ (fieldSlot e.valid i a l)

theorem stable (st : Stable (dirty s q) (spills s q) n) : Stable (owned s q) s.mem n :=
  thenWrite (widen (spilled s q) (fun _ h => .inl h)) (widen st (within s q))

theorem laws (e : CallBoundary b s q) : Laws q (ptr s) Memory.read64 Memory.write64 :=
  ⟨HeapFree.ARM64.law e.valid.heap _,fun _ _ _ _ => readWordWrite _ _ _⟩

theorem scratch (e : CallBoundary b s q) (m : Memory) (x : Word) :
    ∀ i, HeapFree.Slot q.heap i →
      (marshal s m x).read64 (ptr s+word i) = m.read64 (ptr s+word i) := by
  intro i si
  have st : Stable (localBytes s) m (marshal s m x) :=
    (Stable.refl _ _).word (fun _ h => frameWord s 24 (by decide) h)
  exact st.read64 (fun j hj => e.disjoint _ (stateWord si ⟨⟨j,hj⟩,rfl⟩))

theorem initial (e : CallBoundary b s q) : AtHead q (ptr s) q.nodes (spills s q).read64 :=
  AtHead.transfer (load:=s.mem.read64) e.valid ⟨e.valid.members,e.fields.2.2.1,e.fields.2.1,e.fields.2.2.2⟩ (fun _ hi =>
    (spilled s q).read64 (fun j hj => e.disjoint _ (stateWord hi ⟨⟨j,hj⟩,rfl⟩)))

theorem untouched (st : Stable (dirty s q) (spills s q) n) (e : CallBoundary b s q)
    (k : Nat) (hk : k+8 ≤ 24) : n.read64 (address (frame s) k) = (spills s q).read64 (address (frame s) k) := by
  apply st.read64
  rintro i hi (l|⟨j,hj⟩)
  · exact e.disjoint _ l (frameWord s k (by omega) ⟨⟨i,hi⟩,rfl⟩)
  unfold PeerEvict.ARM64.address address at hj
  bv_omega

theorem storedRecord (st : Stable (dirty s q) (spills s q) n) (e : CallBoundary b s q) :
    n.read64 (frame s+32) = record (ptr s) q := by
  refine (st.read64 ?_).trans (readWordWrite _ _ _)
  rintro i hi (l|⟨j,hj⟩)
  · exact e.disjoint _ l (frameWord s 32 (by decide) ⟨⟨i,hi⟩,rfl⟩)
  unfold PeerEvict.ARM64.address at hj
  bv_omega

theorem earlier (m : Memory) (f x : Word) (k l : Nat) (le : k+8 ≤ l) (endL : l ≤ 32) :
    (m.write64 (address f l) x).read64 (address f k) = m.read64 (address f k) := by
  have st : Stable (Contains (address f l) 8) m (m.write64 (address f l) x) :=
    (Stable.refl _ _).word (fun _ y => y)
  apply st.read64
  rintro i hi ⟨j,hj⟩
  unfold PeerEvict.ARM64.address address at hj
  bv_omega

theorem loaded (e : CallBoundary b s q) (h : Stable (owned s q) s.mem n) : HasImage b n :=
  image_transport e.code fun j => h.2.2.2 _ fun a => (e.separate _ a).1 ⟨j,rfl⟩

theorem alignment (e : CallBoundary b s q) : (frame s).toNat % 16 = 0 ∧
    (frame s+24).toNat % 8 = 0 ∧ (frame s+24).toNat + 8 ≤ 2^64 := by
  have := e.stackAlignment
  have := e.stackExtent
  unfold frame
  bv_omega

end Libp2p.StreamReset.ARM64
