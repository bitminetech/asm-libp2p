import Proofs.ShuffleRISCV64Reserve

noncomputable section
namespace Libp2p.Shuffle.RISCV64
open Crypto.RISCV64 Crypto.RISCV64.SailPort

variable {b : Word} {d r f : Relocation} {s t : CPU} {m a : Machine}
set_option maxRecDepth 30000
set_option maxHeartbeats 1200000


set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1800000

variable {q : Layout}

theorem readArgs (g : q.Valid) (acc : q.Access t.mem) (area : RAMWindow q.rangePtr 16)
    (k : Nat) (hk : k+8 ≤ 16) (even : k % 8 = 0) :
    RandomBlock.RISCV64.Allowed t (.read (q.rangePtr+word k) .double) := by
  have pair := accessAt area g.alignedArgs k hk even
  exact ⟨pair,(Bool.and_eq_true _ _).mpr ⟨beq_iff_eq.mpr pair.2,acc.arg g k hk⟩⟩


theorem initializeStack (pc2 : t.pc = b+4) (board : ScalarBoard m) (view : StateAgrees m t)
    (code : Text b d t)
    (g : q.Valid) (acc : q.Access t.mem) (area : RAMWindow q.sp 48) (text : q.wrapper = ⟨b,84⟩) (argArea : RAMWindow q.rangePtr 16)

    (sp2 : t.reg 2 = q.sp) (data : t.reg 10 = q.dataPtr)
    (ptr2 : t.reg 11 = q.rangePtr) (drbg : t.reg 12 = q.drbg)
    (first : t.mem.read64 q.rangePtr = word q.first)
    (count : t.mem.read64 (q.rangePtr+8#64) = word q.count) :
    ∃ v a, Segment b d q.fixed 2 t m 8 v a ∧
      v.pc = b+20 ∧
      v.mem = setup q t.mem ∧
      v.reg 2 = q.sp ∧ v.reg 6 = word q.count ∧ preserved t v := by
  have seg2 : Segment b d q.fixed 2 t m 2 t m := .start
  obtain ⟨a3,f2⟩ := fetch_step (q := q.fixed) (t := t) code (by intro _ _;rfl)
    (board.of_system seg2.system) (seg2.view view) 2 (by decide) pc2 (by
      change [Access.read (t.reg 11+0#64) .double] = _
      rw [ptr2,BitVec.add_zero];rfl) (by
      intro a ha
      obtain rfl := List.mem_singleton.mp ha
      simpa [word] using readArgs g acc argArea 0 (by decide) (by decide))
  obtain ⟨s3,step2⟩ : ∃ v, v = retire d 2 t := ⟨_,rfl⟩
  have seg3 : Segment b d q.fixed 2 t m 3 s3 a3 := by rw [step2]; exact .snoc seg2 f2
  have ef2 := step2.trans (effect2 d t)
  have pc3 : s3.pc = b+8 := by simp [ef2,pc2,BitVec.add_assoc,show t.reg 0#5 = 0#64 from reg_zero t]
  have sp3 : s3.reg 2 = q.sp := by simp [ef2,show t.reg 0#5 = 0#64 from reg_zero t];exact sp2
  have ptr3 : s3.reg 11 = q.rangePtr := by simp [ef2,show t.reg 0#5 = 0#64 from reg_zero t];exact ptr2
  have mem3 : s3.mem = t.mem := by simp [ef2,show t.reg 0#5 = 0#64 from reg_zero t]
  obtain ⟨a4,f3⟩ := fetch_step (q := q.fixed) (t := s3) code (by intro p _;rw [mem3])
    (board.of_system seg3.system) (seg3.view view) 3 (by decide) pc3 (by
      change [Access.read (s3.reg 11+8#64) .double] = _
      rw [ptr3];rfl) (by
      intro a ha
      obtain rfl := List.mem_singleton.mp ha
      rw [mem3]
      exact readArgs g acc argArea 8 (by decide) (by decide))
  obtain ⟨s4,step3⟩ : ∃ v, v = retire d 3 s3 := ⟨_,rfl⟩
  have seg4 : Segment b d q.fixed 2 t m 4 s4 a4 := by rw [step3]; exact .snoc seg3 f3
  have ef3 := step3.trans (effect3 d s3)
  have pc4 : s4.pc = b+12 := by simp [ef3,pc3,BitVec.add_assoc,show t.reg 0#5 = 0#64 from reg_zero t]
  have sp4 : s4.reg 2 = q.sp := by simp [ef3,show t.reg 0#5 = 0#64 from reg_zero t];exact sp3
  have mem4 : s4.mem = t.mem := by simp [ef3,show t.reg 0#5 = 0#64 from reg_zero t,mem3]
  obtain ⟨a5,f4⟩ := fetch_step (q := q.fixed) (t := s4) code (by intro p _;rw [mem4])
    (board.of_system seg4.system) (seg4.view view) 4 (by decide) pc4 rfl (by intro _ h;cases h)
  obtain ⟨s5,step4⟩ : ∃ v, v = retire d 4 s4 := ⟨_,rfl⟩
  have seg5 : Segment b d q.fixed 2 t m 5 s5 a5 := by rw [step4]; exact .snoc seg4 f4
  have ef4 := step4.trans (effect4 d s4)
  have pc5 : s5.pc = b+14 := by simp [ef4,pc4,BitVec.add_assoc,show t.reg 0#5 = 0#64 from reg_zero t]
  have sp5 : s5.reg 2 = q.sp := by simp [ef4,show t.reg 0#5 = 0#64 from reg_zero t];exact sp4
  have mem5 : s5.mem = t.mem := by simp [ef4,show t.reg 0#5 = 0#64 from reg_zero t,mem4]
  obtain ⟨a6,f5⟩ := fetch_step (q := q.fixed) (t := s5) code (by intro p _;rw [mem5])
    (board.of_system seg5.system) (seg5.view view) 5 (by decide) pc5 rfl (by intro _ h;cases h)
  obtain ⟨s6,step5⟩ : ∃ v, v = retire d 5 s5 := ⟨_,rfl⟩
  have seg6 : Segment b d q.fixed 2 t m 6 s6 a6 := by rw [step5]; exact .snoc seg5 f5
  have ef5 := step5.trans (effect5 d s5)
  have pc6 : s6.pc = b+16 := by simp [ef5,pc5,BitVec.add_assoc,show t.reg 0#5 = 0#64 from reg_zero t]
  have sp6 : s6.reg 2 = q.sp := by simp [ef5,show t.reg 0#5 = 0#64 from reg_zero t];exact sp5
  have mem6 : s6.mem = t.mem := by simp [ef5,show t.reg 0#5 = 0#64 from reg_zero t,mem5]
  have base : s6.reg 5 = q.start := by
    simp [ef5,ef4,ef3,ef2,show t.reg 0#5 = 0#64 from reg_zero t,show t.reg 10#5 = q.dataPtr from data,show t.reg 11#5 = q.rangePtr from ptr2,BitVec.add_comm _ q.dataPtr,first,address] <;> rfl
  have rem : s6.reg 6 = word q.count := by
    simp [ef5,ef4,ef3,ef2,show t.reg 0#5 = 0#64 from reg_zero t,show t.reg 10#5 = q.dataPtr from data,show t.reg 11#5 = q.rangePtr from ptr2,BitVec.add_comm _ q.dataPtr,count]
  have key : s6.reg 12 = q.drbg := by
    simp [ef5,ef4,ef3,ef2,show t.reg 0#5 = 0#64 from reg_zero t];exact drbg
  obtain ⟨a7,f6⟩ := fetch_step (q := q.fixed) (t := s6) code (by intro p _;rw [mem6])
    (board.of_system seg6.system) (seg6.view view) 6 (by decide) pc6 (by
      change [Access.write (s6.reg 2+8#64) .double] = _
      rw [sp6];rfl) (by
      intro a ha
      obtain rfl := List.mem_singleton.mp ha
      rw [mem6]
      exact writeStack g acc area 8 (by decide) (by decide))
  obtain ⟨s7,step6⟩ : ∃ v, v = retire d 6 s6 := ⟨_,rfl⟩
  have seg7 : Segment b d q.fixed 2 t m 7 s7 a7 := by rw [step6]; exact .snoc seg6 f6
  have ef6 := step6.trans (effect6 d s6)
  have pc7 : s7.pc = b+18 := by simp [ef6,pc6,BitVec.add_assoc,show t.reg 0#5 = 0#64 from reg_zero t]
  have sp7 : s7.reg 2 = q.sp := by simp [ef6,show t.reg 0#5 = 0#64 from reg_zero t];exact sp6
  have wm : s7.mem = t.mem.write64 (q.sp+8) q.drbg := by
    rw [ef6,memory_write,sp6,key,mem6]
  have ch7 : Delta q.Scratch t.mem s7.mem := by
    rw [wm];exact (Delta.refl _ _).push g 8 (by decide) _
  have base' : s7.reg 5 = q.start := by simp [ef6,show t.reg 0#5 = 0#64 from reg_zero t];exact base
  have rem' : s7.reg 6 = word q.count := by simp [ef6,show t.reg 0#5 = 0#64 from reg_zero t];exact rem
  obtain ⟨a8,f7⟩ := fetch_step (q := q.fixed) (t := s7) code (outerText g ch7 text)
    (board.of_system seg7.system) (seg7.view view) 7 (by decide) pc7 (by
      change [Access.write (s7.reg 2+16#64) .double] = _
      rw [sp7];rfl) (by
      intro a ha
      obtain rfl := List.mem_singleton.mp ha
      exact writeStack g (t := s7) (ch7.pass acc) area 16 (by decide) (by decide))
  obtain ⟨s8,step7⟩ : ∃ v, v = retire d 7 s7 := ⟨_,rfl⟩
  have seg8 : Segment b d q.fixed 2 t m 8 s8 a8 := by rw [step7]; exact .snoc seg7 f7
  have ef7 := step7.trans (effect7 d s7)
  have pc8 : s8.pc = b+20 := by simp [ef7,pc7,BitVec.add_assoc,show t.reg 0#5 = 0#64 from reg_zero t]
  have sp8 : s8.reg 2 = q.sp := by simp [ef7,show t.reg 0#5 = 0#64 from reg_zero t];exact sp7
  have wm2 : s8.mem = s7.mem.write64 (q.sp+16) q.start := by
    rw [ef7,memory_write,sp7,base']
  have mem8 : s8.mem = setup q t.mem := by rw [wm2,wm];rfl
  refine ⟨s8,a8,seg8,pc8,mem8,?_,?_,?_⟩
  · exact sp8
  · simp [ef7,show t.reg 0#5 = 0#64 from reg_zero t];exact rem'
  · have regs (i : Reg) : s8.reg i = s6.reg i := by
      rw [ef7,reg_write,reg_advance,ef6,reg_write,reg_advance]
    constructor
    · simp [savedRegisters,regs,ef5,ef4,ef3,ef2]
    · intro reg hg
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
      rcases hg with h|h|h|h|h|h <;> subst reg <;> simp [regs,ef5,ef4,ef3,ef2]

end Libp2p.Shuffle.RISCV64
