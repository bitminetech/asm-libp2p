import Proofs.IdxAddARM64Frame
import Proofs.IdxAddReduction

namespace Libp2p.IdxAdd.ARM64
open Arm64
open Libp2p.VarintLength.ARM64 (compareFlags compare_carry)
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false
set_option maxRecDepth 6000

def roundSites : List Nat := [5,6,7,8,9,10,11]

def roundsSites : Nat → List Nat
  | 0 => []
  | n+1 => roundSites ++ roundsSites n

structure Partial (base : Word) (s : State) (q : Request) (t : State) (x : Word) (r n : Nat) : Prop where
  pc : t.pc = base + (if n = 0 then 48#64 else 20#64)
  live : t.status = .Running
  mem : t.mem = s.mem
  index : t.readReg64 .x0 = s.readReg64 .x0
  slots : t.readReg64 .x1 = BitVec.ofNat 64 q.slots
  entry : t.readReg64 .x2 = BitVec.ofNat 64 q.entry
  hash : t.readReg64 .x3 = x
  rem : t.readReg64 .x4 = BitVec.ofNat 64 r
  remaining : t.readReg64 .x5 = BitVec.ofNat 64 n
  link : t.readReg64 .lr = s.readReg64 .lr

private theorem compare_z (a b : BitVec 64) : (compareFlags a b).z = (a == b) := by
  have result : (AddWithCarry64 a (~~~b) true).1 = a - b := by
    change (1#65 + ((~~~b).setWidth 65 + a.setWidth 65)).setWidth 64 = _
    rw [BitVec.setWidth_add _ _ (by decide), BitVec.setWidth_add _ _ (by decide)]
    simp only [BitVec.setWidth_setWidth_of_le _ (by decide : 64 ≤ 65), BitVec.setWidth_eq]
    change 1#64 + (~~~b + a) = _
    rw [← BitVec.add_assoc, BitVec.add_comm (1#64) (~~~b), ← BitVec.neg_eq_not_add,
      BitVec.add_comm, ← BitVec.sub_eq_add_neg]
  change ((AddWithCarry64 a (~~~b) true).1 == 0#64) = _
  rw [result]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, BitVec.sub_eq_iff_eq_add, BitVec.zero_add]


private theorem one_round {base : Word} {s t : State} {q : Request} {cells : Cells} {x : Word} {r n : Nat}
    (entry : CallBoundary base s q cells) (inv : Partial base s q t x r (n+1))
    (bound : r < q.slots) (left : n < 64) :
    Located base t roundSites ∧
    Partial base s q (roll t roundSites) (x+x) (reduceStep q.slots x r) n ∧
    observePath t roundSites = roundTrace base := by
  have flag (u : State) (f : PState) : (u.setPState f).advancePC.pstate = f := rfl
  have down : BitVec.ofNat 64 (n+1) - 1#64 = BitVec.ofNat 64 n := by
    rw [BitVec.ofNat_add]; exact BitVec.add_sub_cancel _ _
  have last : (BitVec.ofNat 64 (n+1) == 1#64) = decide (n = 0) := by
    apply Bool.eq_iff_iff.mpr
    rw [beq_iff_eq, decide_eq_true_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat]
    change ((n+1) % 2^64 = 1) ↔ n = 0
    omega
  have word := reduce_word x bound entry.valid.slotsFit
  dsimp only at word
  have selected :
      (if (compareFlags (BitVec.ofNat 64 (incoming x r)) (BitVec.ofNat 64 q.slots)).c then
        BitVec.ofNat 64 (incoming x r) - BitVec.ofNat 64 q.slots else BitVec.ofNat 64 (incoming x r)) =
          BitVec.ofNat 64 (reduceStep q.slots x r) := by
    simpa only [compare_carry, decide_eq_true_eq] using word
  refine ⟨?_, ?_, ?_⟩
  · simp [roundSites, Located, stepEffect, write, instructions, permitted, inv.mem,
      inv.live, entry.code, inv.pc, BitVec.add_assoc]
  · constructor <;> by_cases h : n = 0 <;>
      simp [roundSites, roll, stepEffect, write, inv.pc, inv.live, inv.mem, inv.index, inv.slots,
        inv.entry, inv.hash, inv.rem, inv.remaining, inv.link, flag, compare_z, last, down, incoming_word,
        selected, BitVec.add_assoc, h]
  · simp [roundSites, roundTrace, observePath, stepEffect, write, instructions, accesses, inv.pc,
      BitVec.add_assoc]

theorem rounds {base : Word} {s t : State} {q : Request} {cells : Cells} {x : Word} {r n : Nat}
    (entry : CallBoundary base s q cells) (inv : Partial base s q t x r n)
    (bound : r < q.slots) (left : n ≤ 64) :
    Located base t (roundsSites n) ∧
    (∃ y, Partial base s q (roll t (roundsSites n)) y (reduce q.slots x r n) 0) ∧
    observePath t (roundsSites n) = roundsTrace base n := by
  induction n generalizing t x r with
  | zero => exact ⟨trivial, ⟨x,inv⟩, rfl⟩
  | succ n ih =>
    obtain ⟨loc, after, trace⟩ := one_round entry inv bound left
    obtain ⟨tail, finish, rest⟩ := ih after (reduced_lt x bound) (by omega)
    rw [roundsSites, roll_append, observe_append, roundsTrace, trace, rest, reduce]
    exact ⟨loc.append tail, finish, rfl⟩

end Libp2p.IdxAdd.ARM64
