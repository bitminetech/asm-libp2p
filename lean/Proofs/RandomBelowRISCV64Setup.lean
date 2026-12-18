import Proofs.RandomBelowRISCV64Start
import Proofs.RandomBelowFrame

noncomputable section
namespace Libp2p.RandomBelow.RISCV64
open Crypto.RISCV64 Crypto.RISCV64.SailPort

variable {b : Word} {d r : Relocation} {s t : CPU} {m a : Machine}
set_option maxRecDepth 30000
set_option maxHeartbeats 1200000

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2800000
variable {q : Layout} {x n : Word}

theorem effect5 (d : Relocation) (s : CPU) :
    retire d 5 s = (s.advance 2).put 11 (s.mem.read64 (s.reg 2 + 32)) := rfl

theorem effect6 (d : Relocation) (s : CPU) :
    retire d 6 s = (s.advance 2).put 5 (s.mem.read64 (s.reg 2+0)) := rfl

theorem effect7 (d : Relocation) (s : CPU) :
    retire d 7 s = (s.advance 4).put 6 (s.mem.read64 (s.reg 11+0)) := rfl

theorem effect8 (d : Relocation) (s : CPU) :
    retire d 8 s = (s.advance 2).put 7 (s.reg 0 + 0) := rfl

theorem effect9 (d : Relocation) (s : CPU) :
    retire d 9 s = (s.advance 4).put 28 (s.reg 0 + 64) := rfl

theorem setup (pc5 : t.pc = b+12) (board : ScalarBoard m) (view : StateAgrees m t)
    (code : Text b d t) (sp : t.reg 2 = q.pack)
    (slot : t.mem.read64 (q.pack+32#64) = q.slot) (block : t.mem.read64 q.pack = x)
    (bound : t.mem.read64 q.slot = n)
    (readSlot : RandomBlock.RISCV64.Allowed t (.read (q.pack+32) .double))
    (readBlock : RandomBlock.RISCV64.Allowed t (.read q.pack .double))
    (readBound : RandomBlock.RISCV64.Allowed t (.read q.slot .double)) :
    ∃ u a, Segment b d q 5 t m 10 u a ∧ Inv b x n u u 64 ∧ u.mem = t.mem ∧ u.reg 2 = q.pack ∧
      u.reg 11 = q.slot ∧ u.reg 10 = t.reg 10 ∧ preserved t u := by
  have seg5 : Segment b d q 5 t m 5 t m := .start
  have mem5 : t.mem = t.mem := rfl
  obtain ⟨a6,f5⟩ := fetch_step (q := q) (t := t) code (by intro _ _;rfl)
    (board.of_system seg5.system) (seg5.view view) 5 (by decide) pc5 (by
      change [Access.read (t.reg 2+32) .double] = _
      rw [sp];rfl) (by
      intro acc ha
      obtain rfl := List.mem_singleton.mp ha
      exact readSlot)
  obtain ⟨s6,step5⟩ : ∃ v, v = retire d 5 t := ⟨_,rfl⟩
  have seg6 : Segment b d q 5 t m 6 s6 a6 := by rw [step5]; exact .snoc seg5 f5
  have ef5 := step5.trans (effect5 d t)
  have pc6 : s6.pc = b + 14 := by simp [ef5,show t.reg 2#5 = q.pack from sp,show t.reg 0#5 = 0#64 from reg_zero t,sp,slot,block,bound,pc5,BitVec.add_assoc]
  have mem6 : s6.mem = t.mem := by simp [ef5,show t.reg 2#5 = q.pack from sp,show t.reg 0#5 = 0#64 from reg_zero t,sp,slot,block,bound]
  have sp6 : s6.reg 2 = q.pack := by simp [ef5,show t.reg 2#5 = q.pack from sp,show t.reg 0#5 = 0#64 from reg_zero t,sp,slot,block,bound]
  obtain ⟨a7,f6⟩ := fetch_step (q := q) (t := s6) code (by intro p _; rw [mem6])
    (board.of_system seg6.system) (seg6.view view) 6 (by decide) pc6 (by
      change [Access.read (s6.reg 2+0#64) .double] = _
      rw [sp6,BitVec.add_zero];rfl) (by
      intro acc ha
      obtain rfl := List.mem_singleton.mp ha
      rw [mem6]
      exact readBlock)
  obtain ⟨s7,step6⟩ : ∃ v, v = retire d 6 s6 := ⟨_,rfl⟩
  have seg7 : Segment b d q 5 t m 7 s7 a7 := by rw [step6]; exact .snoc seg6 f6
  have ef6 := step6.trans (effect6 d s6)
  have pc7 : s7.pc = b + 16 := by simp [ef6,ef5,show t.reg 2#5 = q.pack from sp,show t.reg 0#5 = 0#64 from reg_zero t,sp,slot,block,bound,pc5,BitVec.add_assoc]
  have mem7 : s7.mem = t.mem := by simp [ef6,ef5,show t.reg 2#5 = q.pack from sp,show t.reg 0#5 = 0#64 from reg_zero t,sp,slot,block,bound]
  have ptr7 : s7.reg 11 = q.slot := by simp [ef6,ef5,show t.reg 2#5 = q.pack from sp,show t.reg 0#5 = 0#64 from reg_zero t,sp,slot,block,bound]
  obtain ⟨a8,f7⟩ := fetch_step (q := q) (t := s7) code (by intro p _; rw [mem7])
    (board.of_system seg7.system) (seg7.view view) 7 (by decide) pc7 (by
      change [Access.read (s7.reg 11+0#64) .double] = _
      rw [ptr7,BitVec.add_zero];rfl) (by
      intro acc ha
      obtain rfl := List.mem_singleton.mp ha
      rw [mem7]
      exact readBound)
  obtain ⟨s8,step7⟩ : ∃ v, v = retire d 7 s7 := ⟨_,rfl⟩
  have seg8 : Segment b d q 5 t m 8 s8 a8 := by rw [step7]; exact .snoc seg7 f7
  have ef7 := step7.trans (effect7 d s7)
  have pc8 : s8.pc = b + 20 := by simp [ef7,ef6,ef5,show t.reg 2#5 = q.pack from sp,show t.reg 0#5 = 0#64 from reg_zero t,sp,slot,block,bound,pc5,BitVec.add_assoc]
  have mem8 : s8.mem = t.mem := by simp [ef7,ef6,ef5,show t.reg 2#5 = q.pack from sp,show t.reg 0#5 = 0#64 from reg_zero t,sp,slot,block,bound]
  obtain ⟨a9,f8⟩ := fetch_step (q := q) (t := s8) code (by intro p _; rw [mem8])
    (board.of_system seg8.system) (seg8.view view) 8 (by decide) pc8 rfl (by intro _ h; cases h)
  obtain ⟨s9,step8⟩ : ∃ v, v = retire d 8 s8 := ⟨_,rfl⟩
  have seg9 : Segment b d q 5 t m 9 s9 a9 := by rw [step8]; exact .snoc seg8 f8
  have ef8 := step8.trans (effect8 d s8)
  have pc9 : s9.pc = b + 22 := by simp [ef8,ef7,ef6,ef5,show t.reg 2#5 = q.pack from sp,show t.reg 0#5 = 0#64 from reg_zero t,sp,slot,block,bound,pc5,BitVec.add_assoc]
  have mem9 : s9.mem = t.mem := by simp [ef8,ef7,ef6,ef5,show t.reg 2#5 = q.pack from sp,show t.reg 0#5 = 0#64 from reg_zero t,sp,slot,block,bound]
  obtain ⟨a10,f9⟩ := fetch_step (q := q) (t := s9) code (by intro p _; rw [mem9])
    (board.of_system seg9.system) (seg9.view view) 9 (by decide) pc9 rfl (by intro _ h; cases h)
  obtain ⟨s10,step9⟩ : ∃ v, v = retire d 9 s9 := ⟨_,rfl⟩
  have seg10 : Segment b d q 5 t m 10 s10 a10 := by rw [step9]; exact .snoc seg9 f9
  have ef9 := step9.trans (effect9 d s9)
  have pc10 : s10.pc = b + 26 := by simp [ef9,ef8,ef7,ef6,ef5,show t.reg 2#5 = q.pack from sp,show t.reg 0#5 = 0#64 from reg_zero t,sp,slot,block,bound,pc5,BitVec.add_assoc]
  have mem10 : s10.mem = t.mem := by simp [ef9,ef8,ef7,ef6,ef5,show t.reg 2#5 = q.pack from sp,show t.reg 0#5 = 0#64 from reg_zero t,sp,slot,block,bound]
  refine ⟨s10,a10,seg10,?_,mem10,?_,?_,?_,?_⟩
  · constructor <;> first | rfl | assumption | skip
    all_goals try simp [pending,residue_start,word,RandomBlock.word,ef9,ef8,ef7,ef6,ef5,show t.reg 2#5 = q.pack from sp,show t.reg 0#5 = 0#64 from reg_zero t,sp,slot,block,bound,pc5,BitVec.add_assoc]
    all_goals exact ⟨rfl,fun _ _ => rfl⟩
  all_goals try simp [ef9,ef8,ef7,ef6,ef5,show t.reg 2#5 = q.pack from sp,show t.reg 0#5 = 0#64 from reg_zero t,sp,slot,block,bound]
  constructor
  · simp [savedRegisters]
  · intro i hi
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl|rfl <;> simp

end Libp2p.RandomBelow.RISCV64
