import Models.RandomBlockGeometry
import Proofs.RandomBlockMaterial
import UpstreamSHA.Proofs.ARM64.ImportedCallerEntry

namespace Libp2p.RandomBlock
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (caller_outside_delta caller_region_contains_offset write64_cells_outside
  canWrite_write64 canRead_write64)
open Arm64

variable {q : Layout} {m t u : Memory}

theorem reverse {a b : Region} (h : a.Disjoint b) : b.Disjoint a :=
  fun p hx => h p hx.symm

namespace Layout.Valid

theorem bottom (g : q.Valid) : (q.pack - word q.below).toNat = q.pack.toNat - q.below := by
  have := g.low
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show q.below < 2^64 by omega)]
  omega

theorem whole (g : q.Valid) : q.owned.Valid := by
  have := g.low
  have := g.high
  unfold owned Region.Valid
  dsimp only
  rw [g.bottom]
  omega

theorem below (g : q.Valid) : q.child.Valid := by
  have := g.low
  unfold child Region.Valid
  dsimp only
  rw [g.bottom]
  omega

theorem temp (g : q.Valid) : q.temporary.Valid := by
  have := g.high
  have := g.room
  change q.pack.toNat + 64 ≤ _
  omega

theorem inChild (_g : q.Valid) (a : Word) (h : q.child.Contains a) : q.owned.Contains a := by
  unfold owned Region.Contains
  simp only
  change _ ∧ _ < (q.pack - word q.below).toNat + q.below at h
  exact ⟨h.1, Nat.lt_of_lt_of_le h.2 (by omega)⟩

theorem inLocal (g : q.Valid) (a : Word) (h : (Region.mk q.pack q.above).Contains a) :
    q.owned.Contains a := by
  have := g.low
  change q.pack.toNat ≤ a.toNat ∧ a.toNat < q.pack.toNat + q.above at h
  unfold owned Region.Contains
  dsimp only
  rw [g.bottom]
  constructor <;> omega

theorem inTemp (g : q.Valid) (a : Word) (h : q.temporary.Contains a) : q.owned.Contains a := by
  apply g.inLocal
  have := g.room
  exact ⟨h.1,Nat.lt_of_lt_of_le h.2 (Nat.add_le_add_left this _)⟩

theorem belowTemp (g : q.Valid) : q.child.Disjoint q.temporary := by
  rintro a ⟨⟨_,ha⟩,⟨hb,_⟩⟩
  change a.toNat < (q.pack - word q.below).toNat + q.below at ha
  change q.pack.toNat ≤ a.toNat at hb
  rw [g.bottom] at ha
  have := g.low
  omega

theorem childDst (g : q.Valid) : q.child.Disjoint q.state :=
  fun a h => g.stackDst a ⟨g.inChild a h.1, h.2⟩

theorem childSha (g : q.Valid) : q.child.Disjoint q.callee :=
  fun a h => g.stackSha a ⟨g.inChild a h.1, h.2⟩

theorem tempDst (g : q.Valid) : q.temporary.Disjoint q.state :=
  fun a h => g.stackDst a ⟨g.inTemp a h.1, h.2⟩

theorem outside (_g : q.Valid) {r : Region} (ok : r.Valid) (disjoint : q.owned.Disjoint r)
    (i : Nat) (hi : i < r.bytes) : ¬q.owned.Contains (r.base + word i) :=
  fun ha => disjoint _ ⟨ha,caller_region_contains_offset r ok i hi⟩

theorem countValid (g : q.Valid) : q.counter.Valid := by
  have v : q.drbg.toNat + 40 ≤ 2^64 := g.drbg
  change (q.drbg+32).toNat + 8 ≤ 2^64
  rw [BitVec.toNat_add, show (32 : Word).toNat = 32 from rfl, Nat.mod_eq_of_lt (by omega)]
  omega

theorem inCount (g : q.Valid) (a : Word) (h : q.counter.Contains a) : q.input.Contains a := by
  have v : q.drbg.toNat + 40 ≤ 2^64 := g.drbg
  change (q.drbg+32).toNat ≤ a.toNat ∧ a.toNat < (q.drbg+32).toNat+8 at h
  rw [BitVec.toNat_add, show (32 : Word).toNat = 32 from rfl, Nat.mod_eq_of_lt (by omega)] at h
  change q.drbg.toNat ≤ a.toNat ∧ a.toNat < q.drbg.toNat+40
  constructor <;> omega

theorem away (g : q.Valid) {r : Region} (ok : r.Valid) (disjoint : q.input.Disjoint r)
    (i : Nat) (hi : i < r.bytes) : ¬q.counter.Contains (r.base + word i) :=
  fun ha => disjoint _ ⟨g.inCount _ ha,caller_region_contains_offset r ok i hi⟩

theorem countFree (g : q.Valid) (i : Fin 8) :
    ¬q.state.Contains (q.drbg+32+word i.val) ∧ ¬q.child.Contains (q.drbg+32+word i.val) := by
  have a := g.inCount _ (caller_region_contains_offset _ g.countValid _ i.isLt)
  exact ⟨fun h => g.separate _ ⟨h,a⟩,fun h => g.stackDrbg _ ⟨g.inChild _ h,a⟩⟩

end Layout.Valid

namespace Stable

theorem refl (q : Layout) (m : Memory) : Stable q m m :=
  ⟨fun _ _ => rfl,fun _ _ => rfl,fun _ _ h => h⟩

theorem trans (h : Stable q m t) (j : Stable q t u) : Stable q m u :=
  ⟨fun a ha => (j.frame a ha).trans (h.frame a ha), fun a n => (j.write a n).trans (h.write a n),
    fun a n hm => j.read a n (h.read a n hm)⟩

theorem store (h : Stable q m t) (a v : Word) (ok : (Region.mk a 8).Valid)
    (owned : ∀ x, (Region.mk a 8).Contains x → q.owned.Contains x) :
    Stable q m (t.write64 a v) := by
  refine ⟨?_, fun p n => (canWrite_write64 t a v p n).trans (h.write p n),
    fun p n hm => canRead_write64 t a v p n (h.read p n hm)⟩
  intro p hp
  exact (write64_cells_outside t a p v
    (caller_outside_delta _ ok p (fun hx => hp (owned p hx)))).trans (h.frame p hp)

theorem fillStable (h : Stable q m t) (g : q.Valid) (v : Nat → Word) (n : Nat) (hn : n ≤ 8) :
    Stable q m (fill v q.pack t n) := by
  have f := fill_frame v q.pack t n
  refine h.trans ⟨fun p hp => f.frame p ?_, f.write, f.read⟩
  exact Nat.le_trans (show 8*n ≤ 64 by omega)
    (caller_outside_delta _ g.temp p (fun hx => hp (g.inTemp p hx)))

theorem value (h : Stable q m t) {r : Region} (valid : r.Valid) (away : q.owned.Disjoint r)
    (n : Nat) (hn : n+8 ≤ r.bytes) : t.read64 (r.base + word n) = m.read64 (r.base + word n) := by
  apply cell64
  intro i
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact h.frame _ fun hit => away _ ⟨hit,caller_region_contains_offset _ valid _ (by omega)⟩

theorem rest (h : Stable q m t) : Rest q m t :=
  ⟨fun p hp _ => h.frame p hp,h.write,h.read⟩

theorem update (h : Stable q m t) (g : q.Valid) : Rest q m (commit q m t) := by
  unfold commit
  refine ⟨?_,fun p n => (canWrite_write64 _ _ _ p n).trans (h.write p n),
    fun p n hp => canRead_write64 _ _ _ p n (h.read p n hp)⟩
  intro p hp off
  exact (write64_cells_outside _ _ _ _ (caller_outside_delta _ g.countValid _ off)).trans
    (h.frame _ hp)

end Stable

theorem Rest.store (h : Rest q m t) (a v : Word) (ok : (Region.mk a 8).Valid)
    (owned : ∀ x, (Region.mk a 8).Contains x → q.owned.Contains x) :
    Rest q m (t.write64 a v) := by
  refine ⟨?_, fun p n => (canWrite_write64 t a v p n).trans (h.write p n),
    fun p n hm => canRead_write64 t a v p n (h.read p n hm)⟩
  intro p hp off
  exact (write64_cells_outside t a p v
    (caller_outside_delta _ ok p (fun hx => hp (owned p hx)))).trans (h.frame p hp off)

theorem commitLocal (g : q.Valid) (m t : Memory) (n : Nat) (hn : n+8 ≤ q.above) :
    (commit q m t).read64 (q.pack + word n) = t.read64 (q.pack + word n) := by
  apply cell64
  intro i
  unfold commit
  apply write64_cells_outside
  apply caller_outside_delta _ g.countValid
  intro hit
  apply g.stackDrbg _ ⟨?_,g.inCount _ hit⟩
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact g.inLocal _ (caller_region_contains_offset _ (show (Region.mk q.pack q.above).Valid from
    g.high) _ (by change _ < q.above; omega))

theorem commitPacked (g : q.Valid) (h : Packed m t q.pack q.drbg) :
    Packed m (commit q m t) q.pack q.drbg := by
  have localWord (n : Nat) (hn : n+8 ≤ 64) := commitLocal g m t n (Nat.le_trans hn g.room)
  refine ⟨?_,(localWord 8 (by decide)).trans h.start,(localWord 16 (by decide)).trans h.count,
    fun i => (localWord _ (by omega)).trans (h.seed i)⟩
  have eq := localWord 0 (by decide)
  simp [word] at eq
  exact eq.trans h.total

end Libp2p.RandomBlock
