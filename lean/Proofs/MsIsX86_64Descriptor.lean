import Proofs.MsIsX86_64Setup

namespace Libp2p.MsIs.X86_64

open X86
open MplexHeader (Span Disjoint)
open MplexHeader.X86_64.Memory (Agree readWord_disjoint)

set_option maxRecDepth 6000
set_option maxHeartbeats 3000000

private def atWord (s : Cpu) (i : Nat) : Val :=
  callStack s + BitVec.ofNat 64 (8 * (i + 1))

private def value (base : Val) (s : Cpu) (i : Fin 7) : Val :=
  match i.val with
  | 0 => 136
  | 1 => header s
  | 2 => count s
  | 3 => 0
  | 4 => held s - header s
  | 5 => count s
  | _ => resume base

private def address (s : Cpu) (i : Fin 7) : Val :=
  if i.val < 6 then atWord s i.val else callStack s

private def updates : List (Fin 7) := [0, 1, 2, 3, 4, 5, 6]

private def update (base : Val) (s : Cpu) (m : Mem) (i : Fin 7) : Mem :=
  m.writeSize .q (address s i) (value base s i)

private theorem at_job (s : Cpu) (i : Nat) :
    atWord s i = job s + BitVec.ofNat 64 (8 * i) := by
  have hb : (64#64 : Val) = 56#64 + 8#64 := rfl
  change s.regs.rsp - 64#64 + BitVec.ofNat 64 (8 * (i + 1)) =
    s.regs.rsp - 56#64 + BitVec.ofNat 64 (8 * i)
  rw [hb, ← BitVec.sub_sub, Nat.mul_add,
    BitVec.ofNat_add, BitVec.add_comm (BitVec.ofNat 64 (8 * i)),
    ← BitVec.add_assoc, BitVec.sub_add_cancel]

private theorem spelled (base : Val) (s : Cpu) :
    callMemory base s = updates.foldl (update base s) (clearResult s) := by
  unfold callMemory jobMemory updates
  simp only [List.foldl_cons, List.foldl_nil, update]
  have each (i : Fin 7) (fit : i.val < 6) :
      address s i = job s + BitVec.ofNat 64 (8 * i.val) := by
    simpa [address, fit] using at_job s i.val
  rw [each 0 (by decide), each 1 (by decide), each 2 (by decide), each 3 (by decide),
    each 4 (by decide), each 5 (by decide)]
  simp only [show job s + BitVec.ofNat 64 (8 * (0 : Fin 7).val) = job s from BitVec.add_zero _]
  rfl

private def lane (i : Fin 7) : Nat := if i.val < 6 then i.val + 1 else 0

private theorem address_lane (s : Cpu) (i : Fin 7) :
    address s i = callStack s + BitVec.ofNat 64 (8 * lane i) := by
  by_cases h : i.val < 6
  · simp [address, lane, h, atWord]
  · simp [address, lane, h]

private theorem separate (s : Cpu) (i j : Fin 7) (ne : i ≠ j) :
    Disjoint (address s i) 8 (address s j) 8 := by
  rintro a ⟨x, hx, ax⟩ ⟨y, hy, ay⟩
  have addresses : callStack s + BitVec.ofNat 64 (8 * lane i + x) =
      callStack s + BitVec.ofNat 64 (8 * lane j + y) := by
    simpa only [address_lane, BitVec.ofNat_add, BitVec.add_assoc] using ax.symm.trans ay
  have same := congrArg BitVec.toNat ((BitVec.add_right_inj (callStack s)).mp addresses)
  have hi := i.isLt
  have hj := j.isLt
  have bi : 8 * lane i + x < 2^64 := by unfold lane; split <;> omega
  have bj : 8 * lane j + y < 2^64 := by unfold lane; split <;> omega
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt bi, Nat.mod_eq_of_lt bj] at same
  apply ne
  apply Fin.ext
  unfold lane at same
  split at same <;> split at same <;> omega

private theorem retained (base : Val) (s : Cpu) (i : Fin 7) (m : Mem)
    (is : List (Fin 7)) (omits : i ∉ is) :
    Agree (is.foldl (update base s) m) m (address s i) 8 := by
  induction is generalizing m with
  | nil => exact fun _ _ => rfl
  | cons j rest ih =>
    have apart := separate s i j (fun h => omits (by simp [h]))
    intro a inside
    exact (ih _ (fun h => omits (by simp [h])) a inside).trans
      (((show Agree m m (address s i) 8 from fun _ _ => rfl).writeWord apart) a inside)

private theorem word (base : Val) (s : Cpu) (before after : List (Fin 7)) (i : Fin 7)
    (has : updates = before ++ i :: after) (omits : i ∉ after) :
    (callMemory base s).readSize .q (address s i) = value base s i := by
  rw [spelled, has, List.foldl_append, List.foldl_cons, (retained base s i _ after omits).readWord]
  exact readSize_writeSize_q _ _ _

theorem callDescriptor (base : Val) (s : Cpu) :
    ByteEquality.X86_64.descriptor (calleeInput base s) =
      ⟨136, header s, count s, 0, held s - header s⟩ := by
  have wordAt (i : Fin 7) (within : i.val < 6) :
      address s i = job s + BitVec.ofNat 64 (8 * i.val) := by
    simpa [address, within] using at_job s i.val
  have a0 := word base s [] [1, 2, 3, 4, 5, 6] 0 rfl (by decide)
  have a1 := word base s [0] [2, 3, 4, 5, 6] 1 rfl (by decide)
  have a2 := word base s [0, 1] [3, 4, 5, 6] 2 rfl (by decide)
  have a3 := word base s [0, 1, 2] [4, 5, 6] 3 rfl (by decide)
  have a4 := word base s [0, 1, 2, 3] [5, 6] 4 rfl (by decide)
  rw [wordAt 0 (by decide), show job s + BitVec.ofNat 64 (8 * (0 : Fin 7).val) = job s from BitVec.add_zero _] at a0
  rw [wordAt 1 (by decide)] at a1
  rw [wordAt 2 (by decide)] at a2
  rw [wordAt 3 (by decide)] at a3
  rw [wordAt 4 (by decide)] at a4
  change ByteEquality.X86_64.Descriptor.mk _ _ _ _ _ =
    ByteEquality.X86_64.Descriptor.mk _ _ _ _ _
  refine congr (congr (congr (congr (congrArg ByteEquality.X86_64.Descriptor.mk a0) a1) a2) a3) a4

theorem callRightLength (base : Val) (s : Cpu) :
    ByteComparison.X86_64.rightLength (calleeInput base s) = count s := by
  have last := word base s [0, 1, 2, 3, 4] [6] 5 rfl (by decide)
  rw [show address s 5 = atWord s 5 from rfl, at_job s 5] at last
  exact last

end Libp2p.MsIs.X86_64
