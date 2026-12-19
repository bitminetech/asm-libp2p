import Proofs.ShuffleRISCV64Prepare

noncomputable section
namespace Libp2p.Shuffle.RISCV64
open Crypto.RISCV64 Crypto.RISCV64.SailPort

variable {b : Word} {d r f : Relocation} {s t : CPU} {m a : Machine}
set_option maxRecDepth 30000
set_option maxHeartbeats 1200000


set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1800000

variable {q : Layout}

theorem go (pc13 : t.pc = b+32) (board : ScalarBoard m) (view : StateAgrees m t)
    (code : Text b d t)
    (g : q.Valid) (acc : q.Access t.mem) (area : RAMWindow q.sp 48)
    (sp13 : t.reg 2 = q.sp) (slots : Slots q t.mem) :
    ∃ v a, Segment b d q.fixed 13 t m 16 v a ∧
      v.pc = draw b d ∧ v.reg 2 = q.sp ∧
      v.reg 10 = q.drbg ∧ v.reg 11 = q.sp ∧
      v.reg 1 = b+40 ∧
      v.mem = t.mem ∧ preserved t v := by
  have seg13 : Segment b d q.fixed 13 t m 13 t m := .start
  obtain ⟨a14,f13⟩ := fetch_step (q := q.fixed) (t := t) code (by intro _ _;rfl)
    (board.of_system seg13.system) (seg13.view view) 13 (by decide) pc13 (by
      change [Access.read (t.reg 2+8#64) .double] = _
      rw [sp13];rfl) (by
      intro a ha
      obtain rfl := List.mem_singleton.mp ha
      exact readStack g acc area 8 (by decide) (by decide))
  obtain ⟨s14,step13⟩ : ∃ v, v = retire d 13 t := ⟨_,rfl⟩
  have seg14 : Segment b d q.fixed 13 t m 14 s14 a14 := by rw [step13]; exact .snoc seg13 f13
  have ef13 := step13.trans (effect13 d t)
  have pc14 : s14.pc = b+34 := by simp [ef13,pc13,BitVec.add_assoc,show t.reg 0#5 = 0#64 from reg_zero t]
  have mem14 : s14.mem = t.mem := by simp [ef13,show t.reg 0#5 = 0#64 from reg_zero t]
  obtain ⟨a15,f14⟩ := fetch_step (q := q.fixed) (t := s14) code (by intro p _;rw [mem14])
    (board.of_system seg14.system) (seg14.view view) 14 (by decide) pc14 rfl (by intro _ h;cases h)
  obtain ⟨s15,step14⟩ : ∃ v, v = retire d 14 s14 := ⟨_,rfl⟩
  have seg15 : Segment b d q.fixed 13 t m 15 s15 a15 := by rw [step14]; exact .snoc seg14 f14
  have ef14 := step14.trans (effect14 d s14)
  have pc15 : s15.pc = b+36 := by simp [ef14,pc14,BitVec.add_assoc,show t.reg 0#5 = 0#64 from reg_zero t]
  have mem15 : s15.mem = t.mem := by simp [ef14,show t.reg 0#5 = 0#64 from reg_zero t,mem14]
  obtain ⟨a16,f15⟩ := fetch_step (q := q.fixed) (t := s15) code (by intro p _;rw [mem15])
    (board.of_system seg15.system) (seg15.view view) 15 (by decide) pc15 rfl (by intro _ h;cases h)
  obtain ⟨s16,step15⟩ : ∃ v, v = retire d 15 s15 := ⟨_,rfl⟩
  have seg16 : Segment b d q.fixed 13 t m 16 s16 a16 := by rw [step15]; exact .snoc seg15 f15
  have ef15 := step15.trans (effect15 d s15)
  refine ⟨s16,a16,seg16,?_,?_,?_,?_,?_,?_,?_⟩
  · simp [ef15,ef14,ef13,show t.reg 0#5 = 0#64 from reg_zero t,pc13,BitVec.add_assoc,sp13,show t.reg 2 = q.sp from sp13,draw,show t.reg 2#5 = q.sp from sp13] <;> rfl
  · simp [ef15,ef14,ef13,show t.reg 0#5 = 0#64 from reg_zero t,pc13,BitVec.add_assoc,sp13,show t.reg 2 = q.sp from sp13,draw,show t.reg 2#5 = q.sp from sp13] <;> rfl
  · simp [ef15,ef14,ef13,show t.reg 0#5 = 0#64 from reg_zero t,pc13,BitVec.add_assoc,sp13,show t.reg 2 = q.sp from sp13,draw,show t.reg 2#5 = q.sp from sp13] <;> exact slots.drbg
  · simp [ef15,ef14,ef13,show t.reg 0#5 = 0#64 from reg_zero t,pc13,BitVec.add_assoc,sp13,show t.reg 2 = q.sp from sp13,draw,show t.reg 2#5 = q.sp from sp13] <;> rfl
  · simp [ef15,ef14,ef13,show t.reg 0#5 = 0#64 from reg_zero t,pc13,BitVec.add_assoc,sp13,show t.reg 2 = q.sp from sp13,draw,show t.reg 2#5 = q.sp from sp13] <;> rfl
  · simp [ef15,ef14,ef13,show t.reg 0#5 = 0#64 from reg_zero t,pc13,BitVec.add_assoc,sp13,show t.reg 2 = q.sp from sp13,draw,show t.reg 2#5 = q.sp from sp13] <;> rfl
  · constructor
    · simp [savedRegisters,ef15,ef14,ef13]
    · intro reg hg
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
      rcases hg with h|h|h|h|h|h <;> subst reg <;> simp [ef15,ef14,ef13]

end Libp2p.Shuffle.RISCV64
