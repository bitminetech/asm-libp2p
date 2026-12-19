import Proofs.ShuffleRISCV64Steps

noncomputable section
namespace Libp2p.Shuffle.RISCV64
open Crypto.RISCV64 Crypto.RISCV64.SailPort

variable {b : Word} {d r f : Relocation} {s t : CPU} {m a : Machine}
set_option maxRecDepth 30000
set_option maxHeartbeats 1200000


set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1800000

variable {q : Layout}
@[simp] theorem branchPC (s : CPU) (x : Addr) : (branchTo s x).pc = x := rfl
@[simp] theorem branchReg (s : CPU) (x : Addr) (j : Reg) : (branchTo s x).reg j = s.reg j := rfl
@[simp] theorem branchMem (s : CPU) (x : Addr) : (branchTo s x).mem = s.mem := rfl

theorem condition (x : Word) : Branch.taken .geu 1#64 x = decide (x.toNat ≤ 1) := by
  apply Bool.eq_iff_iff.mpr
  simp [Branch.taken,BitVec.ult]

theorem test (pc8 : t.pc = b+20) (board : ScalarBoard m) (view : StateAgrees m t)
    (code : Text b d t) :
    ∃ v a, Segment b d q.fixed 8 t m 10 v a ∧
      v.pc = b + (if (t.reg 6).toNat ≤ 1 then 74 else 26) ∧
      v.mem = t.mem ∧ v.reg 2 = t.reg 2 ∧ v.reg 6 = t.reg 6 ∧ preserved t v := by
  have seg8 : Segment b d q.fixed 8 t m 8 t m := .start
  obtain ⟨a9,f8⟩ := fetch_step (q := q.fixed) (t := t) code (by intro p _; rfl)
    (board.of_system seg8.system) (seg8.view view) 8 (by decide) pc8 rfl (by intro _ h; cases h)
  obtain ⟨s9,step8⟩ : ∃ v, v = retire d 8 t := ⟨_,rfl⟩
  have seg9 : Segment b d q.fixed 8 t m 9 s9 a9 := by rw [step8]; exact .snoc seg8 f8
  have ef8 := step8.trans (effect8 d t)
  have pc9 : s9.pc = b+22 := by simp [ef8,pc8,BitVec.add_assoc,show t.reg 0#5 = 0#64 from reg_zero t]
  have mem9 : s9.mem = t.mem := by simp [ef8,show t.reg 0#5 = 0#64 from reg_zero t]
  obtain ⟨a10,f9⟩ := fetch_step (q := q.fixed) (t := s9) code (by intro _ _;rw [mem9])
    (board.of_system seg9.system) (seg9.view view) 9 (by decide) pc9 rfl (by intro _ h; cases h)
  obtain ⟨s10,step9⟩ : ∃ v, v = retire d 9 s9 := ⟨_,rfl⟩
  have seg10 : Segment b d q.fixed 8 t m 10 s10 a10 := by rw [step9]; exact .snoc seg9 f9
  have ef9 := step9.trans (effect9 d s9)
  refine ⟨s10,a10,seg10,?_,?_,?_,?_,?_⟩
  all_goals by_cases small : (t.reg 6#5).toNat ≤ 1 <;>
    simp [ef9,ef8,pc8,BitVec.add_assoc,condition,show t.reg 0#5 = 0#64 from reg_zero t,small]
  all_goals constructor
  all_goals first
    | simp [savedRegisters]
    | intro j hj; simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
      rcases hj with h|h|h|h|h|h <;> subst j <;> simp

end Libp2p.Shuffle.RISCV64
