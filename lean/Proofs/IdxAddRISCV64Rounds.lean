import Proofs.IdxAddReduction
import Proofs.IdxAddRISCV64Ops
import Proofs.IdxAddRISCV64Setup
import Proofs.IdxAddRISCV64Branches

namespace Libp2p.IdxAdd.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers)
open Libp2p.ShellRoom.RISCV64 (borrow)
set_option maxRecDepth 4500
set_option maxHeartbeats 1800000
set_option linter.unusedSimpArgs false

private theorem subtract_mask (v d : Address) :
    v - ((borrow v d - 1#64) &&& d) = if d.toNat ≤ v.toNat then v - d else v := by
  unfold borrow
  by_cases h : v < d
  · rw [if_pos h, if_neg (Nat.not_le.mpr h)]
    change v - ((1#64 - 1#64) &&& d) = v
    simp
  · rw [if_neg h, if_pos (Nat.le_of_not_lt h)]
    change v - (BitVec.allOnes 64 &&& d) = v - d
    rw [BitVec.allOnes_and]

private theorem combine (x : Address) (r : Nat) :
    (BitVec.ofNat 64 r + BitVec.ofNat 64 r) + (x >>> (63 : Nat)) = BitVec.ofNat 64 (incoming x r) := by
  rw [← incoming_word, BitVec.shiftLeft_eq_mul_twoPow, BitVec.add_comm]
  have double (a : Address) : a + a = a * 2#64 := by
    change a + a = a * (1#64 + 1#64)
    rw [BitVec.mul_add, BitVec.mul_one]
  rw [double]
  rfl

def roundPC (n : Nat) : Fin 27 := if n = 0 then 15 else 5

private theorem Partial.fallen {t : Machine} {state : Address} {q : Request} {x : Address} {r n : Nat}
    (inv : Partial t state q x r n) (base : Address) (i : Fin 27) :
    Partial (fallthrough base i t) state q x r n := by
  constructor <;> rw [reg_fallen _ _ _ _ (by decide) (by decide)]
  · exact inv.index
  · exact inv.slots
  · exact inv.entry
  · exact inv.hash
  · exact inv.rem
  · exact inv.remaining

private theorem Partial.jumped {t : Machine} {state : Address} {q : Request} {x : Address} {r n : Nat}
    (inv : Partial t state q x r n) (base : Address) (i : Fin 27) (target : Address) :
    Partial (jumpAdvanced base i t target) state q x r n := by
  constructor <;> rw [reg_jumped _ _ _ _ _ (by decide) (by decide)]
  · exact inv.index
  · exact inv.slots
  · exact inv.entry
  · exact inv.hash
  · exact inv.rem
  · exact inv.remaining

private theorem round_end {p : Placement} {s t : Machine} {base state query output stop : Address}
    {q : Request} {x : Address} {r n : Nat}
    (b : Boundary p s base state query output stop q.slots)
    (l14 : Live p s base t 14) (partialState : Partial t state q x r n) (small : n < 64) :
    ∃ u, Prefix p base stop state query output q.slots t [event base 14] u ∧
      Live p s base u (roundPC n) ∧ Partial u state q x r n := by
  have h14 := op14 b l14 partialState.remaining
  have last : BitVec.ofNat 64 n = 0#64 ↔ n = 0 := by
    rw [← BitVec.toNat_inj, BitVec.toNat_ofNat]
    change n % 2^64 = 0 ↔ _
    omega
  by_cases h : n = 0
  · rw [if_neg (fun eq => eq (last.mpr h))] at h14
    refine ⟨_, h14, ⟨stable_fallthrough l14.stable, l14.same, ?_⟩, ?_⟩
    · rw [pc_fallen, roundPC, if_pos h]
      change some (base + 38#64 + 2#64) = some (base + 40#64)
      rw [BitVec.add_assoc]
      rfl
    · exact partialState.fallen _ _
  · rw [if_pos (mt last.mp h)] at h14
    refine ⟨_, h14, ⟨stable_jump l14.stable, l14.same, ?_⟩, ?_⟩
    · rw [pc_jumped, roundPC, if_neg h]
    · exact partialState.jumped _ _ _

theorem one_round {p : Placement} {s t : Machine} {base state query output stop : Address}
    {q : Request} {cells : Cells} (b : Boundary p s base state query output stop q.slots)
    (inputs : Inputs p s state query q cells)
    {x : Address} {r n : Nat} (l5 : Live p s base t 5) (inv : Partial t state q x r (n+1))
    (bound : r < q.slots) (small : n < 64) :
    ∃ u, Prefix p base stop state query output q.slots t (roundTrace base) u ∧
      Live p s base u (roundPC n) ∧ Partial u state q (x+x) (reduceStep q.slots x r) n := by
  let m5 := t
  let rem := BitVec.ofNat 64 r
  let hi := x >>> (63 : Nat)
  let v := (rem + rem) + hi
  let d := BitVec.ofNat 64 q.slots
  let mask := (borrow v d - 1#64) &&& d
  have a5_13 : m5.regs.get? .x13 = some (x) := by
    simp (disch := decide) only [m5,
      writeAdvanced, finishAt, prepared, read_put, read_put_other, inv.hash, inv.rem, inv.remaining, inv.slots, rem, d]
  have h5 := op5 b l5 a5_13
  let m6 := writeAdvanced base 5 m5 .x16 (hi)
  have l6 : Live p s base m6 6 := l5.written .x16 _ rfl rfl
  have a6_13 : m6.regs.get? .x13 = some (x) := by
    simp (disch := decide) only [m6, m5,
      writeAdvanced, finishAt, prepared, read_put, read_put_other, inv.hash, inv.rem, inv.remaining, inv.slots, rem, d]
  have h6 := op6 b l6 a6_13
  let m7 := writeAdvanced base 6 m6 .x13 (x+x)
  have l7 : Live p s base m7 7 := l6.written .x13 _ rfl rfl
  have a7_14 : m7.regs.get? .x14 = some (rem) := by
    simp (disch := decide) only [m7, m6, m5,
      writeAdvanced, finishAt, prepared, read_put, read_put_other, inv.hash, inv.rem, inv.remaining, inv.slots, rem, d]
  have h7 := op7 b l7 a7_14
  let m8 := writeAdvanced base 7 m7 .x14 (rem + rem)
  have l8 : Live p s base m8 8 := l7.written .x14 _ rfl rfl
  have a8_14 : m8.regs.get? .x14 = some (rem + rem) := by
    simp (disch := decide) only [m8, m7, m6, m5,
      writeAdvanced, finishAt, prepared, read_put, read_put_other, inv.hash, inv.rem, inv.remaining, inv.slots, rem, d]
  have a8_16 : m8.regs.get? .x16 = some (hi) := by
    simp (disch := decide) only [m8, m7, m6, m5,
      writeAdvanced, finishAt, prepared, read_put, read_put_other, inv.hash, inv.rem, inv.remaining, inv.slots, rem, d]
  have h8 := op8 b l8 a8_14 a8_16
  let m9 := writeAdvanced base 8 m8 .x14 (v)
  have l9 : Live p s base m9 9 := l8.written .x14 _ rfl rfl
  have a9_14 : m9.regs.get? .x14 = some (v) := by
    simp (disch := decide) only [m9, m8, m7, m6, m5,
      writeAdvanced, finishAt, prepared, read_put, read_put_other, inv.hash, inv.rem, inv.remaining, inv.slots, rem, d]
  have a9_11 : m9.regs.get? .x11 = some (d) := by
    simp (disch := decide) only [m9, m8, m7, m6, m5,
      writeAdvanced, finishAt, prepared, read_put, read_put_other, inv.hash, inv.rem, inv.remaining, inv.slots, rem, d]
  have h9 := op9 b l9 a9_14 a9_11
  let m10 := writeAdvanced base 9 m9 .x16 (borrow v d)
  have l10 : Live p s base m10 10 := l9.written .x16 _ rfl rfl
  have a10_16 : m10.regs.get? .x16 = some (borrow v d) := by
    simp (disch := decide) only [m10, m9, m8, m7, m6, m5,
      writeAdvanced, finishAt, prepared, read_put, read_put_other, inv.hash, inv.rem, inv.remaining, inv.slots, rem, d]
  have h10 := op10 b l10 a10_16
  let m11 := writeAdvanced base 10 m10 .x16 (borrow v d - 1#64)
  have l11 : Live p s base m11 11 := l10.written .x16 _ rfl rfl
  have a11_16 : m11.regs.get? .x16 = some (borrow v d - 1#64) := by
    simp (disch := decide) only [m11, m10, m9, m8, m7, m6, m5,
      writeAdvanced, finishAt, prepared, read_put, read_put_other, inv.hash, inv.rem, inv.remaining, inv.slots, rem, d]
  have a11_11 : m11.regs.get? .x11 = some (d) := by
    simp (disch := decide) only [m11, m10, m9, m8, m7, m6, m5,
      writeAdvanced, finishAt, prepared, read_put, read_put_other, inv.hash, inv.rem, inv.remaining, inv.slots, rem, d]
  have h11 := op11 b l11 a11_16 a11_11
  let m12 := writeAdvanced base 11 m11 .x16 (mask)
  have l12 : Live p s base m12 12 := l11.written .x16 _ rfl rfl
  have a12_14 : m12.regs.get? .x14 = some (v) := by
    simp (disch := decide) only [m12, m11, m10, m9, m8, m7, m6, m5,
      writeAdvanced, finishAt, prepared, read_put, read_put_other, inv.hash, inv.rem, inv.remaining, inv.slots, rem, d]
  have a12_16 : m12.regs.get? .x16 = some (mask) := by
    simp (disch := decide) only [m12, m11, m10, m9, m8, m7, m6, m5,
      writeAdvanced, finishAt, prepared, read_put, read_put_other, inv.hash, inv.rem, inv.remaining, inv.slots, rem, d]
  have h12 := op12 b l12 a12_14 a12_16
  let m13 := writeAdvanced base 12 m12 .x14 (v - mask)
  have l13 : Live p s base m13 13 := l12.written .x14 _ rfl rfl
  have a13_15 : m13.regs.get? .x15 = some (BitVec.ofNat 64 (n+1)) := by
    simp (disch := decide) only [m13, m12, m11, m10, m9, m8, m7, m6, m5,
      writeAdvanced, finishAt, prepared, read_put, read_put_other, inv.hash, inv.rem, inv.remaining, inv.slots, rem, d]
  have h13 := op13 b l13 a13_15
  let m14 := writeAdvanced base 13 m13 .x15 (BitVec.ofNat 64 (n+1) - 1#64)
  have l14 : Live p s base m14 14 := l13.written .x15 _ rfl rfl
  have reduced : v - mask = BitVec.ofNat 64 (reduceStep q.slots x r) := by
    unfold mask
    rw [subtract_mask]
    have val : v = BitVec.ofNat 64 (incoming x r) := combine x r
    rw [val]
    exact reduce_word x bound inputs.valid.slotsFit
  have down : BitVec.ofNat 64 (n+1) - 1#64 = BitVec.ofNat 64 n := by
    rw [BitVec.ofNat_add]
    exact BitVec.add_sub_cancel _ _
  have path : Prefix p base stop state query output q.slots t
      [event base 5,event base 6,event base 7,event base 8,event base 9,
       event base 10,event base 11,event base 12,event base 13] m14 :=
    h5.append (h6.append (h7.append (h8.append (h9.append (h10.append (h11.append (h12.append (h13))))))))
  have partialState : Partial m14 state q (x+x) (reduceStep q.slots x r) n := by
    constructor
    all_goals
      simp (disch := decide) only [m14, m13, m12, m11, m10, m9, m8, m7, m6, m5,
      writeAdvanced, finishAt, prepared, read_put, read_put_other, inv.index, inv.slots, inv.entry, down, reduced]
  obtain ⟨u, finish, live, inv'⟩ := round_end b l14 partialState small
  exact ⟨u, path.append finish, live, inv'⟩

theorem rounds {p : Placement} {s t : Machine} {base state query output stop : Address}
    {q : Request} {cells : Cells} (b : Boundary p s base state query output stop q.slots)
    (inputs : Inputs p s state query q cells)
    {x : Address} {r n : Nat} (live : Live p s base t (roundPC n)) (inv : Partial t state q x r n)
    (bound : r < q.slots) (small : n ≤ 64) :
    ∃ u y, Prefix p base stop state query output q.slots t (roundsTrace base n) u ∧
      Live p s base u 15 ∧ Partial u state q y (reduce q.slots x r n) 0 := by
  induction n generalizing t x r with
  | zero => exact ⟨t, x, fun _ _ h => h, live, inv⟩
  | succ n ih =>
    obtain ⟨u, path, next, regs⟩ := one_round b inputs live inv bound small
    obtain ⟨v, y, tail, final, out⟩ := ih next regs (reduced_lt x bound) (by omega)
    exact ⟨v, y, path.append tail, final, out⟩

end Libp2p.IdxAdd.RISCV64
