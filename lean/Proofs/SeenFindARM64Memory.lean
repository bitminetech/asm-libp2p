import Proofs.SeenFindARM64Segments
import Proofs.SeenFindTransport
import Proofs.IdxFindARM64Equal
import Std.Tactic.BVDecide

namespace Libp2p.SeenFind.ARM64
open Arm64
open IdxFind (Word Request DataAt)
open IdxFind.ARM64 (Contains)
open VarintLength.ARM64 (write8_perm write64_outside write8_allPerm)

set_option maxRecDepth 8000
set_option maxHeartbeats 9000000
set_option linter.unusedSimpArgs false

theorem readByteWrite (m : Memory) (p a : Word) (v : BitVec 8) :
    (m.write8 p v).read8 a = if a = p then v else m.read8 a := by
  by_cases e : a = p <;> simp [Memory.read8, Memory.write8, e]

theorem cellByteWrite (m : Memory) (p a : Word) (v : BitVec 8) (h : a ≠ p) :
    (m.write8 p v).cells a = m.cells a := by simp [Memory.write8, h]

theorem readWordWrite (m : Memory) (p : Word) (v : Word) :
    (m.write64 p v).read64 p = v := by
  simp only [Memory.read64, Memory.write64, readByteWrite]
  have h (i j : BitVec 64) (h : i ≠ j) : p + i ≠ p + j := by
    intro e
    apply h
    bv_omega
  simp (config := {decide := true}) [h]
  bv_decide

theorem agreeRead32 (m t : Memory) (p : Word)
    (h : ∀ j < 4, t.cells (address p j) = m.cells (address p j)) :
    t.read32 p = m.read32 p := by
  have r (j : Nat) (hj : j < 4) : t.read8 (address p j) = m.read8 (address p j) := by
    simp only [Memory.read8, h j hj]
  simp only [Memory.read32, ← show address p 0 = p + 0#64 from rfl,
    ← show address p 1 = p + 1#64 from rfl, ← show address p 2 = p + 2#64 from rfl,
    ← show address p 3 = p + 3#64 from rfl,
    r 0 (by decide), r 1 (by decide), r 2 (by decide), r 3 (by decide)]

private theorem writeNoLazy (m : Memory) (base a : Word) (v : BitVec 8)
    (h : m.isLazyFree a = false) : (m.write8 base v).isLazyFree a = false := by
  unfold Memory.isLazyFree at *
  by_cases addr : a = base
  · subst a
    simp only [Memory.write8]
    cases m.rawPerm base <;> rfl
  · simpa only [Memory.write8, if_neg addr] using h

theorem readable {m t : Memory}
    (perm : ∀ a, t.perm a = m.perm a) (monotone : ∀ a, m.isLazyFree a = false → t.isLazyFree a = false) (base : Word) (width : Nat)
    (readable : m.canRead base width = true) : t.canRead base width = true := by
  have live (n : Nat) (addr : Word) (h : m.allNoLazyFree addr n = true) :
      t.allNoLazyFree addr n = true := by
    induction n generalizing addr with
    | zero => rfl
    | succ n ih =>
      rw [Memory.allNoLazyFree.eq_2] at h ⊢
      obtain ⟨first, rest⟩ := Bool.and_eq_true_iff.mp h
      have before : m.isLazyFree addr = false := by
        cases hl : m.isLazyFree addr <;> simp_all
      exact Bool.and_eq_true_iff.mpr ⟨by simp [monotone addr before], ih _ rest⟩
  have permissions (n : Nat) (addr : Word) :
      t.allPerm (fun x => x.r) addr n = m.allPerm (fun x => x.r) addr n := by
    induction n generalizing addr with
    | zero => rfl
    | succ n ih => simp only [Memory.allPerm.eq_2, perm, ih]
  unfold Memory.canRead at *
  obtain ⟨permission, noLazy⟩ := Bool.and_eq_true_iff.mp readable
  exact Bool.and_eq_true_iff.mpr
    ⟨by rwa [permissions], live width base noLazy⟩

theorem writeByteReadable (m : Memory) (base : Word) (v : BitVec 8) {a : Word} {w : Nat}
    (h : m.canRead a w = true) : (m.write8 base v).canRead a w = true :=
  readable (fun p => write8_perm m base p v)
    (fun p => writeNoLazy m base p v) a w h

theorem writeWordReadable (m : Memory) (base : Word) (v : Word) {a : Word} {w : Nat}
    (h : m.canRead a w = true) : (m.write64 base v).canRead a w = true := by
  apply readable (fun p => by simp only [Memory.write64, write8_perm]) _ a w h
  intro p hp
  unfold Memory.write64
  repeat apply writeNoLazy
  exact hp

theorem spAlignedOf (s : State) (h : s.sp.toNat % 16 = 0) : s.spAligned = true := by
  have zero : s.sp &&& 15#64 = 0 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and]
    change s.sp.toNat &&& (2 ^ 4 - 1) = 0
    rw [Nat.and_two_pow_sub_one_eq_mod]
    exact h
  simp [State.spAligned, zero]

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


theorem writeGrant (m : Memory) (p v a : Word) (n : Nat) :
    (m.write64 p v).canWrite a n = m.canWrite a n := by
  simp only [Memory.canWrite,Memory.write64,write8_allPerm]

def Stable (P : Word → Prop) (m n : Memory) : Prop :=
  (∀ a, n.perm a = m.perm a) ∧
  (∀ a k, m.canRead a k = true → n.canRead a k = true) ∧
  (∀ a k, n.canWrite a k = m.canWrite a k) ∧
  (∀ a, ¬P a → n.cells a = m.cells a)

variable {P : Word → Prop} {m n : Memory}

theorem Stable.refl (P : Word → Prop) (m : Memory) : Stable P m m :=
  ⟨fun _ => rfl,fun _ _ h => h,fun _ _ => rfl,fun _ _ => rfl⟩

theorem Stable.word (h : Stable P m n) {p v : Word}
    (fits : ∀ a, Contains p 8 a → P a) : Stable P m (n.write64 p v) := by
  refine ⟨fun a => by simp only [Memory.write64,write8_perm,h.1],
    fun a k ha => writeWordReadable n p v (h.2.1 a k ha),
    fun a k => (writeGrant _ _ _ _ _).trans (h.2.2.1 a k),?_⟩
  intro a ha
  exact (write64_outside _ _ _ _ (fun j eq => ha (fits a ⟨⟨j.val,by omega⟩,eq⟩))).trans (h.2.2.2 a ha)

theorem Stable.read8 (h : Stable P m n) (a : Word) (out : ¬P a) :
    n.read8 a = m.read8 a := by simp only [Memory.read8,h.2.2.2 _ out]

theorem Stable.read64 {P : Word → Prop} {m t : Memory} {a : Word}
    (hf : Stable P m t) (apart : ∀ i < 8, ¬ P (address a i)) :
    t.read64 a = m.read64 a := by
  simp only [Memory.read64]
  have same (i : Nat) (hi : i < 8) : t.read8 (address a i) = m.read8 (address a i) :=
    hf.read8 _ (apart _ hi)
  simp only [← show address a 0 = a + 0#64 from rfl,
    ← show address a 1 = a + 1#64 from rfl, ← show address a 2 = a + 2#64 from rfl,
    ← show address a 3 = a + 3#64 from rfl, ← show address a 4 = a + 4#64 from rfl,
    ← show address a 5 = a + 5#64 from rfl, ← show address a 6 = a + 6#64 from rfl,
    ← show address a 7 = a + 7#64 from rfl,
    same 0 (by decide), same 1 (by decide), same 2 (by decide), same 3 (by decide),
    same 4 (by decide), same 5 (by decide), same 6 (by decide), same 7 (by decide)]


theorem Stable.data {q : Request} {x y : Word} (h : Stable P m n) (v : IdxFind.Valid q)
    (data : DataAt m.read64 m.read32 m.read8 x y q)
    (away : ∀ a, Contains x q.extent a ∨ Contains y 80 a → ¬P a) :
    DataAt n.read64 n.read32 n.read8 x y q := by
  refine data_transport v data P away (fun _ d => h.read64 (fun j hj => d _ ⟨⟨j,hj⟩,rfl⟩))
    (fun _ d => agreeRead32 m n _ ?_) h.read8
  exact fun i hi => h.2.2.2 _ (d _ ⟨⟨i,hi⟩,rfl⟩)


variable {b : Word} {s : State} {q : Request}

def half (s : State) :=
  (s.mem.write64 (frame s) (s.readReg64 .x29)).write64 (frame s+8) (s.readReg64 .lr)

theorem half_stable (s : State) : Stable (Contains (frame s) 32) s.mem (half s) := by
  apply Stable.word
  · apply (Stable.refl _ _).word
    exact fun _ ⟨j,h⟩ => ⟨⟨j.val,by omega⟩,h⟩
  · exact fun _ ha => subrange 8 (by decide : 8+8 ≤ 32) ha

theorem saved (s : State) : Stable (Contains (frame s) 32) s.mem (spills s) := by
  apply Stable.word
  · exact (half_stable s).word (fun _ ha => subrange 16 (by decide : 16+8 ≤ 32) ha)
  · exact fun _ ha => subrange 24 (by decide : 24+8 ≤ 32) ha

def owned (s : State) (a : Word) := Contains (frame s) 32 a ∨ Contains (s.readReg64 .x2) 8 a
def result (s : State) (q : Request) := (spills s).write64 (s.readReg64 .x2) (IdxFind.reference q)

theorem intermediate (s : State) (q : Request) : Stable (owned s) s.mem (result s q) := by
  apply Stable.word _ (fun _ h => Or.inr h)
  have h := saved s
  exact ⟨h.1,h.2.1,h.2.2.1,fun a ha => h.2.2.2 a (fun x => ha (.inl x))⟩

theorem finished (s : State) (q : Request) : Stable (owned s) s.mem (expected s q) :=
  (intermediate s q).word (fun _ h => .inr h)

theorem loaded (e : CallBoundary b s q) (h : Stable (owned s) s.mem n) : HasImage b n := by
  apply image_transport e.code
  intro j
  apply h.2.2.2
  rintro (stack|out)
  · exact (e.privateStack _ stack).1 ⟨j,rfl⟩
  · exact (e.separate _ out).1 ⟨j,rfl⟩

theorem stack_loaded (e : CallBoundary b s q) (h : Stable (Contains (frame s) 32) s.mem n) :
    HasImage b n :=
  loaded e ⟨h.1,h.2.1,h.2.2.1,fun a ha => h.2.2.2 a (fun x => ha (.inl x))⟩

end Libp2p.SeenFind.ARM64
