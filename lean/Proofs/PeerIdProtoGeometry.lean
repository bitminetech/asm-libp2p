import Models.PeerIdProtoGeometry
import Proofs.PeerIdProtoMaterial
import UpstreamSHA.Proofs.ARM64.ImportedCallerEntry

namespace Libp2p.PeerIdProto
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

theorem start (g : q.Valid) : q.key.toNat = q.dst.toNat + 8 := by
  have : q.dst.toNat + 56 ≤ 2^64 := g.dst
  unfold key
  rw [BitVec.toNat_add, show (8 : Word).toNat = 8 from rfl, Nat.mod_eq_of_lt (by omega)]

theorem keyAligned (g : q.Valid) : q.key.toNat % 8 = 0 := by
  rw [g.start]; have := g.dstAligned; omega

theorem key (g : q.Valid) : q.state.Valid := by
  have : q.dst.toNat + 56 ≤ 2^64 := g.dst
  change q.key.toNat + 32 ≤ 2^64
  rw [g.start]; omega

theorem body (g : q.Valid) (a : Word) (h : q.state.Contains a) : q.temporary.Contains a := by
  change q.key.toNat ≤ a.toNat ∧ a.toNat < q.key.toNat + 32 at h
  change q.dst.toNat ≤ a.toNat ∧ a.toNat < q.dst.toNat + 56
  rw [g.start] at h
  omega

theorem apart (g : q.Valid) : q.state.Disjoint q.input :=
  fun a h => g.separate a ⟨g.body _ h.1,h.2⟩

theorem keySha (g : q.Valid) : q.state.Disjoint q.callee :=
  fun a h => g.dstSha a ⟨g.body _ h.1,h.2⟩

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

theorem childInput (g : q.Valid) : q.child.Disjoint q.input :=
  fun a h => g.stackTranscript a ⟨g.inChild _ h.1,h.2⟩

theorem childKey (g : q.Valid) : q.child.Disjoint q.state :=
  fun a h => g.stackDst a ⟨g.inChild a h.1, g.body a h.2⟩

theorem childSha (g : q.Valid) : q.child.Disjoint q.callee :=
  fun a h => g.stackSha a ⟨g.inChild a h.1, h.2⟩

theorem away (_g : q.Valid) {r : Region} (ok : r.Valid) (disjoint : q.temporary.Disjoint r)
    (i : Nat) (hi : i < r.bytes) : ¬q.temporary.Contains (r.base + word i) :=
  fun ha => disjoint _ ⟨ha,caller_region_contains_offset r ok i hi⟩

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

theorem fillStable (h : Stable q m t) (g : q.Valid) (v : Nat → Word) (n : Nat) (hn : n ≤ 7) :
    Stable q m (fill v q.dst t n) := by
  have f := fill_frame v q.dst t n
  refine h.trans ⟨fun p _ hp => f.frame p ?_, f.write, f.read⟩
  exact Nat.le_trans (show 8*n ≤ 56 by omega) (caller_outside_delta _ g.dst p hp)

theorem value (h : Stable q m t) (g : q.Valid) (n : Nat) (hn : n+8 ≤ 152) :
    t.read64 (q.transcript + word n) = m.read64 (q.transcript + word n) := by
  apply cell64
  intro i
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact h.frame _ (g.outside g.transcript g.stackTranscript _ (by change _ < 152; omega))
    (g.away g.transcript g.separate _ (by change _ < 152; omega))

theorem packed (h : Stable q m t) (g : q.Valid) (entry : Header m q.transcript) :
    Packed m t q.transcript q.transcript := by
  refine ⟨?_, (h.value g 8 (by decide)).trans entry.start,
    (h.value g 16 (by decide)).trans entry.count, entry.bound, ?_⟩
  · simpa [word] using (h.value g 0 (by decide)).trans (by simpa [word] using entry.total :
      m.read64 (q.transcript + word 0) = 152)
  · intro i _ hi
    unfold Memory.read8
    rw [h.frame (q.transcript + word i) (g.outside g.transcript g.stackTranscript i hi) (g.away g.transcript g.separate i hi)]

end Stable

end Libp2p.PeerIdProto
