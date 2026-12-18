import Proofs.ReseedBounds

namespace Libp2p.Reseed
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

theorem Stable.inputRead (h : Stable q m t) (g : q.Valid) (access : q.Access m)
    (n : Nat) (hn : n+8 ≤ 32) : t.canRead (q.entropy + word n) 8 = true :=
  h.read _ _ (caller_region_read m _ g.entropy access.entropyRead n 8 hn)

theorem Stable.keyRead (h : Stable q m t) (g : q.Valid) (access : q.Access m)
    (n : Nat) (hn : n+8 ≤ 32) : t.canRead (q.key + word n) 8 = true :=
  h.read _ _ (caller_region_read m _ g.key access.keyRead n 8 hn)

theorem afterFill (v : Nat → Word) (p : Word) (m : Arm64.Memory) (n : Nat)
    (hn : 88 ≤ n) (low : n+8 ≤ 2^64) (i : Fin 8) :
    (fill v p m 11).cells (p + word n + word i.val) = m.cells (p + word n + word i.val) := by
  apply (fill_frame _ _ _ _).frame
  unfold Off
  rw [BitVec.add_assoc, ← BitVec.ofNat_add,BitVec.add_comm,BitVec.add_sub_cancel,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega


end Libp2p.Reseed
