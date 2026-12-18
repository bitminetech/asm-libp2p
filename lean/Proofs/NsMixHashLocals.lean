import Proofs.NsMixHashBounds

namespace Libp2p.NsMixHash
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (caller_region_write caller_region_read)
variable {q : Layout} {m t : Arm64.Memory}

theorem Layout.Valid.slot (g : q.Valid) (n : Nat) (hn : n+8 ≤ q.above) :
    (Region.mk (q.pack + word n) 8).Valid ∧
    ∀ a, (Region.mk (q.pack + word n) 8).Contains a → q.owned.Contains a := by
  have := g.high
  have eq : (q.pack + word n).toNat = q.pack.toNat + n := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show n < 2^64 by omega),
      Nat.mod_eq_of_lt (show q.pack.toNat + n < 2^64 by omega)]
  constructor
  · change (q.pack + word n).toNat + 8 ≤ 2^64
    omega
  · intro a ha
    apply g.inLocal
    change (q.pack + word n).toNat ≤ a.toNat ∧ a.toNat < (q.pack + word n).toNat + 8 at ha
    change q.pack.toNat ≤ a.toNat ∧ a.toNat < q.pack.toNat + q.above
    constructor <;> omega

theorem Stable.localStore (h : Stable q m t) (g : q.Valid) (v : Word) (n : Nat)
    (hn : n+8 ≤ q.above) : Stable q m (t.write64 (q.pack + word n) v) :=
  h.store _ _ (g.slot n hn).1 (g.slot n hn).2

theorem Stable.localWrite (h : Stable q m t) (g : q.Valid) (access : q.Access m)
    (n : Nat) (hn : n+8 ≤ q.above) : t.canWrite (q.pack + word n) 8 = true :=
  (h.write _ _).trans (caller_region_write m _ g.localValid
    (fun a ha => access.stackWrite a (g.inLocal _ ha)) n 8 hn)

theorem Stable.prefixWrite (h : Stable q m t) (g : q.Valid) (access : q.Access m)
    (n : Nat) (hn : n+8 ≤ 65592) : t.canWrite (q.transcript + word n) 8 = true :=
  (h.write _ _).trans (caller_region_write m _ g.transcript access.transcriptWrite n 8 hn)

theorem Stable.keyRead (h : Stable q m t) (g : q.Valid) (access : q.Access m)
    (n : Nat) (hn : n+8 ≤ 32) : t.canRead (q.key + word n) 8 = true :=
  h.read _ _ (caller_region_read m _ g.key access.keyRead n 8 hn)

theorem afterFill (g : q.Valid) (v : Nat → Word) (m : Arm64.Memory) (n : Nat)
    (hn : n+8 ≤ q.above) (i : Fin 8) :
    (fill v (q.transcript+24) m 4).cells (q.pack + word n + word i.val) =
      m.cells (q.pack + word n + word i.val) := by
  have here := (g.slot n hn).2 _ (Crypto.ARM64.Imported.caller_region_contains_offset _
    (g.slot n hn).1 _ i.isLt)
  exact (fill_frame _ _ _ _).frame _ (Crypto.ARM64.Imported.caller_outside_delta _
    g.temp _ (fun h => g.stackTranscript _ ⟨here, g.inTemp _ h⟩))

theorem lanes (m t : Arm64.Memory) (p key : Word) (i : Fin 4) :
    (fill (lane m key) (p+24) t 4).read64 (p + word (24 + 8*i.val)) =
      m.read64 (key + word (8*i.val)) := by
  unfold word
  rw [BitVec.ofNat_add,← BitVec.add_assoc]
  exact filled (lane m key) (p+24) t i.val 4 i.isLt (by decide)

end Libp2p.NsMixHash
