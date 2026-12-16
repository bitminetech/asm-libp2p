import Proofs.PruneToARM64Segments
import Proofs.PeerEvictARM64Memory
import Proofs.GSSendPruneARM64Equal
namespace Libp2p.PruneTo.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}

open SeenFind (AtByte)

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

theorem loaded (e : CallBoundary b s q) (h : Stable (owned s q) s.mem n) : HasImage b n :=
  image_transport e.code fun j => h.2.2.2 _ fun a => (e.separate _ a).1 ⟨j,rfl⟩

theorem alignment (e : CallBoundary b s q) : (frame s).toNat % 16 = 0 := by
  have := e.stackAlignment
  have := e.stackExtent
  unfold frame
  bv_omega

abbrev peek := Memory.read64
abbrev poke := Memory.write64
theorem unchanged (m : Memory) (P : Word → Prop) : Stable P m m :=
  Stable.refl _ _

theorem kept {P : Word → Prop} {m n : Memory} (h : Stable P m n) {x : Word}
    (g : ∀ a, AtByte x 8 a → ¬P a) : peek n x = peek m x :=
  h.read64 (fun i hi => g _ ⟨⟨i,hi⟩,rfl⟩)

theorem changed {P : Word → Prop} {m n : Memory} (h : Stable P m n) (x v : Word)
    (g : ∀ a, AtByte x 8 a → P a) : Stable P m (poke n x v) :=
  h.word g

theorem freshWord {m : Memory} {x y : Word} (v : Word)
    (sep : ∀ a, AtByte x 8 a → ¬AtByte y 8 a) :
    peek (poke m y v) x = peek m x :=
  kept (changed (unchanged m (AtByte y 8)) y v (fun _ h => h)) sep

theorem stackRange {x : Word} {j : Nat} (ok : j+8 ≤ 112)
    (h : AtByte (frame s+word j) 8 x) : localBytes s x :=
  (subrange j ok h)
theorem stackBase {x : Word} (h : AtByte (frame s) 8 x) : localBytes s x :=
  stackRange (j:=0) (by decide) (by simpa [word,BitVec.add_zero] using h)

def Kept (s t : State) : Prop :=
  ∀ i : BitVec 5, 16 ≤ i.toNat → i ≠ 29#5 → i ≠ 30#5 → i ≠ 31#5 →
    t.readReg64 (.gpr i) = s.readReg64 (.gpr i)

theorem keepSmall {i : BitVec 5} (hi : 16 ≤ i.toNat) (j : BitVec 5) (hj : j.toNat < 16) :
    i ≠ j := by intro h; subst j; omega




def AtPC (s t : State) (loc : Word) (m : Memory) :=
  t.pc = loc ∧ t.status = .Running ∧ t.sp = frame s ∧ ambient t = ambient {s with sp := frame s} ∧ Kept s t ∧ t.readReg64 .x29 = frame s ∧ t.mem = m


theorem apart {p a : Word} {i j : Nat} (hi : i+8 ≤ 112) (hj : j+8 ≤ 112)
    (diff : i+8 ≤ j ∨ j+8 ≤ i) (h : AtByte (p+word i) 8 a) : ¬AtByte (p+word j) 8 a := by
  obtain ⟨⟨x,hx⟩,rfl⟩ := h
  rintro ⟨⟨y,hy⟩,eq⟩
  simp only [BitVec.add_assoc,BitVec.add_right_inj,word,← BitVec.ofNat_add] at eq
  have z := congrArg BitVec.toNat eq
  simp only [BitVec.toNat_ofNat] at z
  omega




theorem firstPair (s : State) : Stable (localBytes s) s.mem
    ((s.mem.write64 (frame s) (s.readReg64 .x29)).write64 (frame s+8) (s.readReg64 .lr)) :=
  ((unchanged _ _).word (fun _ h => stackBase h)).word
    (fun _ h => stackRange (j:=8) (by decide) h)

theorem spilled (s : State) : Stable (localBytes s) s.mem (spills s) :=
  (firstPair s).word (fun _ h => stackRange (j:=16) (by decide) h)

theorem original (e : CallBoundary b s q) {a : Word} (h : fields s q a) :
    peek (spills s) a = peek s.mem a := by
  apply kept (spilled s)
  intro x z hx
  exact (e.data a (.inl h) x z).elim (e.disjoint x hx).1 (e.disjoint x hx).2

def extra (s : State) (q : Request) (a : Word) :=
  edits s q a ∨ AtByte (frame s+word 24) 88 a
def Saved (s : State) (q : Request) := Stable (extra s q) (spills s)

theorem extraOwned {a : Word} (h : extra s q a) : owned s q a := by
  rcases h with h|h
  · exact .inr h
  · exact .inl (subrange 24 (by decide : 24+88 ≤ 112) h)

theorem full (h : Saved s q m) : Stable (owned s q) s.mem m :=
  thenWrite (widen (spilled s) (fun _ => Or.inl)) (widen h (fun _ => extraOwned))

theorem packed (h : Saved s q m) (i : Nat) (lo : 24 ≤ i) (hi : i+8 ≤ 112) (v : Word) :
    Saved s q (poke m (frame s+word i) v) := by
  apply changed h
  intro a ha
  have eq : frame s+word i = frame s+word 24+word (i-24) := by
    unfold word
    rw [BitVec.add_assoc,← BitVec.ofNat_add,Nat.add_sub_of_le lo]
  rw [eq] at ha
  exact .inr (subrange (i-24) (by omega) ha)

theorem extension (e : CallBoundary b s q) : Saved s q (poke (spills s) (cell (ptr s) q+16) (deadline q)) :=
  changed (unchanged _ _) _ _ (fun _ h => .inl (.inl (.inr (.inl (e.cellData _ h)))))

theorem savedJoin (e : CallBoundary b s q) : Saved s q (joined s q) := by
  have d := packed (extension e) 72 (by decide) (by decide) (peerOffset q)
  have d := packed d 80 (by decide) (by decide) (topicOffset q)
  exact packed d 24 (by decide) (by decide) q.duration

theorem readSlot (e : CallBoundary b s q) (h : Saved s q m) (i : Nat) (hi : i+8 ≤ 24)  :
    peek m (frame s+word i) = peek (spills s) (frame s+word i) := by
  apply kept h
  intro a ha u
  rcases u with u|u
  · exact e.reserved a (subrange i (by omega) ha) u
  · obtain ⟨⟨x,hx⟩,rfl⟩ := ha
    obtain ⟨⟨y,hy⟩,eq⟩ := u
    simp only [BitVec.add_assoc,BitVec.add_right_inj,word,← BitVec.ofNat_add] at eq
    have z := congrArg BitVec.toNat eq
    simp only [BitVec.toNat_ofNat] at z
    omega

theorem above (a b : Word) :
    ((VarintLength.ARM64.compareFlags a b).c && !(VarintLength.ARM64.compareFlags a b).z) =
      decide (b < a) := by
  have z : (VarintLength.ARM64.compareFlags a b).z = (a - b == 0) := by
    change ((AddWithCarry64 a (~~~b) true).1 == 0) = _
    have sub : (AddWithCarry64 a (~~~b) true).1 = a - b := by
      change (1#65 + (((~~~b).setWidth 65) + a.setWidth 65)).setWidth 64 = _
      rw [BitVec.setWidth_add _ _ (by decide), BitVec.setWidth_add _ _ (by decide)]
      simp only [BitVec.setWidth_setWidth_of_le _ (by decide : 64 ≤ 65), BitVec.setWidth_eq]
      bv_omega
    rw [sub]
  rw [VarintLength.ARM64.compare_carry,z]
  apply Bool.eq_iff_iff.mpr
  simp
  bv_omega

end Libp2p.PruneTo.ARM64
