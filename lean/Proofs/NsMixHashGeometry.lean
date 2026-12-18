import Models.NsMixHashGeometry
import Proofs.NsMixHashMaterial
import UpstreamSHA.Proofs.ARM64.ImportedCallerEntry

namespace Libp2p.NsMixHash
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
  have v : q.transcript.toNat + 65592 ≤ 2^64 := g.transcript
  change (q.transcript + 24).toNat + 32 ≤ 2^64
  rw [BitVec.toNat_add,show (24 : Word).toNat = 24 from rfl, Nat.mod_eq_of_lt (by omega)]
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

theorem inTemp (g : q.Valid) (a : Word) (h : q.temporary.Contains a) : q.input.Contains a := by
  have v : q.transcript.toNat + 65592 ≤ 2^64 := g.transcript
  change (q.transcript+24).toNat ≤ a.toNat ∧ a.toNat < (q.transcript+24).toNat + 32 at h
  rw [BitVec.toNat_add,show (24 : Word).toNat = 24 from rfl, Nat.mod_eq_of_lt (by omega)] at h
  change q.transcript.toNat ≤ a.toNat ∧ a.toNat < q.transcript.toNat + 65592
  constructor <;> omega

theorem childInput (g : q.Valid) : q.child.Disjoint q.input :=
  fun a h => g.stackTranscript a ⟨g.inChild _ h.1,h.2⟩

theorem childKey (g : q.Valid) : q.child.Disjoint q.state :=
  fun a h => g.stackKey a ⟨g.inChild a h.1, h.2⟩

theorem childSha (g : q.Valid) : q.child.Disjoint q.callee :=
  fun a h => g.stackSha a ⟨g.inChild a h.1, h.2⟩

theorem away (g : q.Valid) {r : Region} (ok : r.Valid) (disjoint : q.input.Disjoint r)
    (i : Nat) (hi : i < r.bytes) : ¬q.temporary.Contains (r.base + word i) :=
  fun ha => disjoint _ ⟨g.inTemp _ ha,caller_region_contains_offset r ok i hi⟩

theorem offPrefix (g : q.Valid) (i : Nat) (hi : i < 65592) (off : i < 24 ∨ 56 ≤ i) :
    ¬q.temporary.Contains (q.transcript + word i) := by
  have v : q.transcript.toNat + 65592 ≤ 2^64 := g.transcript
  intro h
  change (q.transcript+24).toNat ≤ (q.transcript+word i).toNat ∧
    (q.transcript+word i).toNat < (q.transcript+24).toNat + 32 at h
  rw [BitVec.toNat_add,show (24 : Word).toNat = 24 from rfl, Nat.mod_eq_of_lt (by omega),
    BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h
  omega

theorem outside (_g : q.Valid) {r : Region} (ok : r.Valid) (disjoint : q.owned.Disjoint r)
    (i : Nat) (hi : i < r.bytes) : ¬q.owned.Contains (r.base + word i) :=
  fun ha => disjoint _ ⟨ha,caller_region_contains_offset r ok i hi⟩

end Layout.Valid

namespace Stable

theorem refl (q : Layout) (m : Memory) : Stable q m m :=
  ⟨fun _ _ _ => rfl,fun _ _ => rfl,fun _ _ h => h⟩

theorem trans (h : Stable q m t) (j : Stable q t u) : Stable q m u :=
  ⟨fun a ha hb => (j.frame a ha hb).trans (h.frame a ha hb), fun a n => (j.write a n).trans (h.write a n),
    fun a n hm => j.read a n (h.read a n hm)⟩

theorem store (h : Stable q m t) (a v : Word) (ok : (Region.mk a 8).Valid)
    (owned : ∀ x, (Region.mk a 8).Contains x → q.owned.Contains x) :
    Stable q m (t.write64 a v) := by
  refine ⟨?_, fun p n => (canWrite_write64 t a v p n).trans (h.write p n),
    fun p n hm => canRead_write64 t a v p n (h.read p n hm)⟩
  intro p hp ht
  exact (write64_cells_outside t a p v
    (caller_outside_delta _ ok p (fun hx => hp (owned p hx)))).trans (h.frame p hp ht)

theorem fillStable (h : Stable q m t) (g : q.Valid) (v : Nat → Word) (n : Nat) (hn : n ≤ 4) :
    Stable q m (fill v (q.transcript + 24) t n) := by
  have f := fill_frame v (q.transcript + 24) t n
  refine h.trans ⟨fun p _ hp => f.frame p ?_, f.write, f.read⟩
  exact Nat.le_trans (show 8*n ≤ 32 by omega) (caller_outside_delta _ g.temp p hp)

theorem value (h : Stable q m t) (g : q.Valid) (n : Nat) (hn : n+8 ≤ 32) :
    t.read64 (q.key + word n) = m.read64 (q.key + word n) := by
  apply cell64
  intro i
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact h.frame _ (g.outside g.key g.stackKey _ (by change _ < 32; omega))
    (g.away g.key (reverse g.separate) _ (by change _ < 32; omega))

theorem packed (h : Stable q m t) (g : q.Valid) (entry : Header m q.transcript)
    (prev : ∀ i : Fin 4, t.read64 (q.transcript + word (24 + 8*i.val)) = m.read64 (q.key + word (8*i.val))) :
    Packed m t q.transcript q.key q.transcript := by
  have keep (i : Nat) (hi : i < 65592) (off : i < 24 ∨ 56 ≤ i) :
      t.cells (q.transcript + word i) = m.cells (q.transcript + word i) :=
    h.frame _ (g.outside g.transcript g.stackTranscript i hi) (g.offPrefix i hi off)
  have hdr (n : Nat) (hn : n+8 ≤ 24) :
      t.read64 (q.transcript + word n) = m.read64 (q.transcript + word n) := by
    apply cell64
    intro i
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact keep _ (by omega) (by omega)
  refine ⟨?_, (hdr 8 (by decide)).trans entry.start, (hdr 16 (by decide)).trans entry.count,
    entry.bound, prev, ?_⟩
  · simpa [word] using (hdr 0 (by decide)).trans (by simpa [word] using entry.total :
      m.read64 (q.transcript + word 0) = 65592)
  · intro i lo hi
    unfold Memory.read8
    rw [keep i hi (.inr lo)]

end Stable
end Libp2p.NsMixHash
