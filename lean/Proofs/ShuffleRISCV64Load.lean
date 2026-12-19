import Proofs.ShuffleRISCV64Test

noncomputable section
namespace Libp2p.Shuffle.RISCV64
open Crypto.RISCV64 Crypto.RISCV64.SailPort

variable {b : Word} {d r f : Relocation} {s t : CPU} {m a : Machine}
set_option maxRecDepth 30000
set_option maxHeartbeats 1200000


set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1800000

variable {q : Layout}

theorem readStack (g : q.Valid) (acc : q.Access t.mem) (area : RAMWindow q.sp 48)
    (k : Nat) (hk : k+8 ≤ 48) (even : k % 8 = 0) :
    RandomBlock.RISCV64.Allowed t (.read (q.sp+word k) .double) := by
  have pair := accessAt area g.inner.aligned k hk even
  exact ⟨pair,(Bool.and_eq_true _ _).mpr ⟨beq_iff_eq.mpr pair.2,acc.load g k hk⟩⟩

theorem loadPair (pc16 : t.pc = b+40) (board : ScalarBoard m) (view : StateAgrees m t)
    (code : Text b d t) (g : q.Valid) (acc : q.Access t.mem)
    (area : RAMWindow q.sp 48) (sp16 : t.reg 2 = q.sp) (p k : Nat)
    (sel : t.mem.read64 q.sp = word p) (first : t.mem.read64 (q.sp+16#64) = q.start)
    (last : t.mem.read64 (q.sp+24#64) = word k) :
    ∃ v a, Segment b d (q.plan p k) 16 t m 23 v a ∧
      v.pc = b+56 ∧ v.mem = t.mem ∧
      v.reg 2 = q.sp ∧ v.reg 6 = word k ∧
      v.reg 5 = q.addr p ∧ v.reg 28 = q.addr k ∧ preserved t v := by
  have seg16 : Segment b d (q.plan p k) 16 t m 16 t m := .start
  obtain ⟨a17,f16⟩ := fetch_step (q := (q.plan p k)) (t := t) code (by intro _ _;rfl)
    (board.of_system seg16.system) (seg16.view view) 16 (by decide) pc16 (by
      change [Access.read (t.reg 2+0#64) .double] = _
      rw [sp16,BitVec.add_zero];rfl) (by
      intro a ha
      obtain rfl := List.mem_singleton.mp ha
      simpa [word] using readStack g acc area 0 (by decide) (by decide))
  obtain ⟨s17,step16⟩ : ∃ v, v = retire d 16 t := ⟨_,rfl⟩
  have seg17 : Segment b d (q.plan p k) 16 t m 17 s17 a17 := by rw [step16]; exact .snoc seg16 f16
  have ef16 := step16.trans (effect16 d t)
  have pc17 : s17.pc = b+42 := by simp [ef16,pc16,BitVec.add_assoc,show t.reg 0#5 = 0#64 from reg_zero t]
  have mem17 : s17.mem = t.mem := by simp [ef16,show t.reg 0#5 = 0#64 from reg_zero t]
  have sp17 : s17.reg 2 = q.sp := by simp [ef16,show t.reg 0#5 = 0#64 from reg_zero t,sp16,show t.reg 2#5 = q.sp from sp16]
  obtain ⟨a18,f17⟩ := fetch_step (q := (q.plan p k)) (t := s17) code (by intro p _;rw [mem17])
    (board.of_system seg17.system) (seg17.view view) 17 (by decide) pc17 (by
      change [Access.read (s17.reg 2+16#64) .double] = _
      rw [sp17];rfl) (by
      intro a ha
      obtain rfl := List.mem_singleton.mp ha
      rw [mem17]
      exact readStack g acc area 16 (by decide) (by decide))
  obtain ⟨s18,step17⟩ : ∃ v, v = retire d 17 s17 := ⟨_,rfl⟩
  have seg18 : Segment b d (q.plan p k) 16 t m 18 s18 a18 := by rw [step17]; exact .snoc seg17 f17
  have ef17 := step17.trans (effect17 d s17)
  have pc18 : s18.pc = b+44 := by simp [ef17,pc17,BitVec.add_assoc,show t.reg 0#5 = 0#64 from reg_zero t]
  have mem18 : s18.mem = t.mem := by simp [ef17,show t.reg 0#5 = 0#64 from reg_zero t,mem17]
  have sp18 : s18.reg 2 = q.sp := by simp [ef17,show t.reg 0#5 = 0#64 from reg_zero t,mem17,sp17,show s17.reg 2#5 = q.sp from sp17]
  obtain ⟨a19,f18⟩ := fetch_step (q := (q.plan p k)) (t := s18) code (by intro p _;rw [mem18])
    (board.of_system seg18.system) (seg18.view view) 18 (by decide) pc18 (by
      change [Access.read (s18.reg 2+24#64) .double] = _
      rw [sp18];rfl) (by
      intro a ha
      obtain rfl := List.mem_singleton.mp ha
      rw [mem18]
      exact readStack g acc area 24 (by decide) (by decide))
  obtain ⟨s19,step18⟩ : ∃ v, v = retire d 18 s18 := ⟨_,rfl⟩
  have seg19 : Segment b d (q.plan p k) 16 t m 19 s19 a19 := by rw [step18]; exact .snoc seg18 f18
  have ef18 := step18.trans (effect18 d s18)
  have pc19 : s19.pc = b+46 := by simp [ef18,pc18,BitVec.add_assoc,show t.reg 0#5 = 0#64 from reg_zero t]
  have mem19 : s19.mem = t.mem := by simp [ef18,show t.reg 0#5 = 0#64 from reg_zero t,mem18]
  obtain ⟨a20,f19⟩ := fetch_step (q := (q.plan p k)) (t := s19) code (by intro p _;rw [mem19])
    (board.of_system seg19.system) (seg19.view view) 19 (by decide) pc19 rfl (by intro _ h;cases h)
  obtain ⟨s20,step19⟩ : ∃ v, v = retire d 19 s19 := ⟨_,rfl⟩
  have seg20 : Segment b d (q.plan p k) 16 t m 20 s20 a20 := by rw [step19]; exact .snoc seg19 f19
  have ef19 := step19.trans (effect19 d s19)
  have pc20 : s20.pc = b+48 := by simp [ef19,pc19,BitVec.add_assoc,show t.reg 0#5 = 0#64 from reg_zero t]
  have mem20 : s20.mem = t.mem := by simp [ef19,show t.reg 0#5 = 0#64 from reg_zero t,mem19]
  obtain ⟨a21,f20⟩ := fetch_step (q := (q.plan p k)) (t := s20) code (by intro p _;rw [mem20])
    (board.of_system seg20.system) (seg20.view view) 20 (by decide) pc20 rfl (by intro _ h;cases h)
  obtain ⟨s21,step20⟩ : ∃ v, v = retire d 20 s20 := ⟨_,rfl⟩
  have seg21 : Segment b d (q.plan p k) 16 t m 21 s21 a21 := by rw [step20]; exact .snoc seg20 f20
  have ef20 := step20.trans (effect20 d s20)
  have pc21 : s21.pc = b+50 := by simp [ef20,pc20,BitVec.add_assoc,show t.reg 0#5 = 0#64 from reg_zero t]
  have mem21 : s21.mem = t.mem := by simp [ef20,show t.reg 0#5 = 0#64 from reg_zero t,mem20]
  obtain ⟨a22,f21⟩ := fetch_step (q := (q.plan p k)) (t := s21) code (by intro p _;rw [mem21])
    (board.of_system seg21.system) (seg21.view view) 21 (by decide) pc21 rfl (by intro _ h;cases h)
  obtain ⟨s22,step21⟩ : ∃ v, v = retire d 21 s21 := ⟨_,rfl⟩
  have seg22 : Segment b d (q.plan p k) 16 t m 22 s22 a22 := by rw [step21]; exact .snoc seg21 f21
  have ef21 := step21.trans (effect21 d s21)
  have pc22 : s22.pc = b+54 := by simp [ef21,pc21,BitVec.add_assoc,show t.reg 0#5 = 0#64 from reg_zero t]
  have mem22 : s22.mem = t.mem := by simp [ef21,show t.reg 0#5 = 0#64 from reg_zero t,mem21]
  obtain ⟨a23,f22⟩ := fetch_step (q := (q.plan p k)) (t := s22) code (by intro p _;rw [mem22])
    (board.of_system seg22.system) (seg22.view view) 22 (by decide) pc22 rfl (by intro _ h;cases h)
  obtain ⟨s23,step22⟩ : ∃ v, v = retire d 22 s22 := ⟨_,rfl⟩
  have seg23 : Segment b d (q.plan p k) 16 t m 23 s23 a23 := by rw [step22]; exact .snoc seg22 f22
  have ef22 := step22.trans (effect22 d s22)
  have pc23 : s23.pc = b+56 := by simp [ef22,pc22,BitVec.add_assoc,show t.reg 0#5 = 0#64 from reg_zero t]
  have mem23 : s23.mem = t.mem := by simp [ef22,show t.reg 0#5 = 0#64 from reg_zero t,mem22]
  refine ⟨s23,a23,seg23,pc23,mem23,?_,?_,?_,?_,?_⟩
  · simp [ef22,ef21,ef20,ef19,ef18,ef17,ef16,show t.reg 0#5 = 0#64 from reg_zero t,sp16,show t.reg 2#5 = q.sp from sp16,BitVec.add_comm _ q.start,address]
  · simp [ef22,ef21,ef20,ef19,ef18,ef17,ef16,show t.reg 0#5 = 0#64 from reg_zero t,sp16,sel,first,last,show t.reg 2#5 = q.sp from sp16,BitVec.add_comm _ q.start,address] <;> rfl
  · simp [ef22,ef21,ef20,ef19,ef18,ef17,ef16,show t.reg 0#5 = 0#64 from reg_zero t,sp16,sel,first,last,show t.reg 2#5 = q.sp from sp16,BitVec.add_comm _ q.start,address] <;> rfl
  · simp [ef22,ef21,ef20,ef19,ef18,ef17,ef16,show t.reg 0#5 = 0#64 from reg_zero t,sp16,sel,first,last,show t.reg 2#5 = q.sp from sp16,BitVec.add_comm _ q.start,address] <;> rfl
  · constructor
    · simp [savedRegisters,ef22,ef21,ef20,ef19,ef18,ef17,ef16,show t.reg 0#5 = 0#64 from reg_zero t]
    · intro reg hg
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
      rcases hg with h|h|h|h|h|h <;> subst reg <;> simp [ef22,ef21,ef20,ef19,ef18,ef17,ef16,show t.reg 0#5 = 0#64 from reg_zero t]

end Libp2p.Shuffle.RISCV64
