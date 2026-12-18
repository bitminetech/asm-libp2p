import Proofs.PeerIdProtoBounds

namespace Libp2p.PeerIdProto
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
    (n : Nat) (hn : n+8 ≤ 56) : t.canWrite (q.dst + word n) 8 = true :=
  (h.write _ _).trans (caller_region_write m _ g.dst access.dstWrite n 8 hn)

theorem Stable.inputRead (h : Stable q m t) (g : q.Valid) (access : q.Access m)
    (n : Nat) (hn : n+8 ≤ 152) : t.canRead (q.transcript + word n) 8 = true :=
  h.read _ _ (caller_region_read m _ g.transcript access.transcriptRead n 8 hn)


theorem afterFill (g : q.Valid) (v : Nat → Word) (m : Arm64.Memory) (k : Nat) (hk : k ≤ 7) (n : Nat)
    (hn : n+8 ≤ q.above) (i : Fin 8) :
    (fill v q.dst m k).cells (q.pack + word n + word i.val) =
      m.cells (q.pack + word n + word i.val) := by
  have here := (g.slot n hn).2 _ (Crypto.ARM64.Imported.caller_region_contains_offset _
    (g.slot n hn).1 _ i.isLt)
  exact (fill_frame _ _ _ _).frame _ (Nat.le_trans (show 8*k ≤ 56 by omega) (Crypto.ARM64.Imported.caller_outside_delta _
    g.dst _ (fun h => g.stackDst _ ⟨here,h⟩)))


end Libp2p.PeerIdProto
