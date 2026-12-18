import Models.ReseedGeometry
import Proofs.ReseedMaterial
import UpstreamSHA.Proofs.ARM64.ImportedCallerEntry

namespace Libp2p.Reseed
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
  change q.pack.toNat + 88 ≤ _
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

theorem childKey (g : q.Valid) : q.child.Disjoint q.state :=
  fun a h => g.stackKey a ⟨g.inChild a h.1, h.2⟩

theorem childSha (g : q.Valid) : q.child.Disjoint q.callee :=
  fun a h => g.stackSha a ⟨g.inChild a h.1, h.2⟩

theorem tempKey (g : q.Valid) : q.temporary.Disjoint q.state :=
  fun a h => g.stackKey a ⟨g.inTemp a h.1, h.2⟩

theorem outside (_g : q.Valid) {r : Region} (ok : r.Valid) (disjoint : q.owned.Disjoint r)
    (i : Nat) (hi : i < r.bytes) : ¬q.owned.Contains (r.base + word i) :=
  fun ha => disjoint _ ⟨ha,caller_region_contains_offset r ok i hi⟩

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

theorem fillStable (h : Stable q m t) (g : q.Valid) (v : Nat → Word) (n : Nat) (hn : n ≤ 11) :
    Stable q m (fill v q.pack t n) := by
  have f := fill_frame v q.pack t n
  refine h.trans ⟨fun p hp => f.frame p ?_, f.write, f.read⟩
  exact Nat.le_trans (show 8*n ≤ 88 by omega)
    (caller_outside_delta _ g.temp p (fun hx => hp (g.inTemp p hx)))

theorem value (h : Stable q m t) {r : Region} (valid : r.Valid) (away : q.owned.Disjoint r)
    (n : Nat) (hn : n+8 ≤ r.bytes) : t.read64 (r.base + word n) = m.read64 (r.base + word n) := by
  apply cell64
  intro i
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact h.frame _ fun hit => away _ ⟨hit,caller_region_contains_offset _ valid _ (by omega)⟩

end Stable
end Libp2p.Reseed
