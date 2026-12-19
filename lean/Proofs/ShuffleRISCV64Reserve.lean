import Proofs.ShuffleRISCV64Loop

noncomputable section
namespace Libp2p.Shuffle.RISCV64
open Crypto.RISCV64 Crypto.RISCV64.SailPort

variable {b : Word} {d r f : Relocation} {s t : CPU} {m a : Machine}
set_option maxRecDepth 30000
set_option maxHeartbeats 1200000


set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1800000


variable {v : CPU} {c : Machine}

theorem reserve (e : Entry b d r f s m) :
    let q := buffers b d r f s
    ∃ u o, Segment b d q.fixed 0 s m 2 u o ∧
      u.pc = b+4 ∧ u.reg 2 = q.sp ∧
      u.reg 10 = q.dataPtr ∧ u.reg 11 = q.rangePtr ∧ u.reg 12 = q.drbg ∧
      Delta q.Scratch s.mem u.mem ∧ preserved s u ∧
      u.mem.read64 (q.sp+40) = s.reg 1 := by
  intro q
  have g : q.Valid := e.valid
  have pc0 : s.pc = b+word 0 := by simpa [word,RandomBlock.word] using e.pc

  have board := e.board
  have view := e.view
  have code := e.text (t := s) (.refl _ _)
  have seg0 : Segment b d q.fixed 0 s m 0 s m := .start
  obtain ⟨a1,f0⟩ := fetch_step (q := q.fixed) (t := s) code (by intro p _; rfl)
    (board.of_system seg0.system) (seg0.view view) 0 (by decide) pc0 rfl (by intro _ h; cases h)
  obtain ⟨s1,step0⟩ : ∃ v, v = retire d 0 s := ⟨_,rfl⟩
  have seg1 : Segment b d q.fixed 0 s m 1 s1 a1 := by rw [step0]; exact .snoc seg0 f0
  have ef0 := step0.trans (effect0 d s)
  have pc1 : s1.pc = b+2 := by simp [ef0,e.pc]
  have sp1 : s1.reg 2 = q.sp := by simp [ef0,q,Layout.sp,buffers,BitVec.sub_eq_add_neg]
  have mem1 : s1.mem = s.mem := by simp [ef0]
  obtain ⟨a2,f1⟩ := fetch_step (q := q.fixed) (t := s1) code (by intro _ _;rw [mem1])
    (board.of_system seg1.system) (seg1.view view) 1 (by decide) pc1 (by
      change [Access.write (s1.reg 2+40#64) .double] = _
      rw [sp1];rfl) (by
      intro a ha
      obtain rfl := List.mem_singleton.mp ha
      rw [mem1]
      exact writeStack g e.access e.frameRAM 40 (by decide) (by decide))
  obtain ⟨s2,step1⟩ : ∃ v, v = retire d 1 s1 := ⟨_,rfl⟩
  have seg2 : Segment b d q.fixed 0 s m 2 s2 a2 := by rw [step1]; exact .snoc seg1 f1
  have ef1 := step1.trans (effect1 d s1)

  have regs (j : Reg) : s2.reg j = s1.reg j := by rw [ef1,reg_write,reg_advance]
  have ra : s1.reg 1 = s.reg 1 := by simp [ef0]
  have mem2 : s2.mem = s.mem.write64 (q.sp+40) (s.reg 1) := by
    rw [ef1,memory_write,mem1,sp1,ra]
  refine ⟨s2,a2,seg2,?_,(regs 2).trans sp1,?_,?_,?_,?_,?_,?_⟩
  · simp [ef1,pc1,BitVec.add_assoc]
  · rw [regs];simp [ef0];rfl
  · rw [regs];simp [ef0];rfl
  · rw [regs];simp [ef0];rfl
  · rw [mem2];exact (Delta.refl _ _).push g 40 (by decide) _
  · have k := RandomBlock.RISCV64.preservePut s s 2 2 (s.reg 2+(-48)) (by decide) ⟨rfl,fun _ _ => rfl⟩
    rw [← ef0] at k
    refine ⟨?_,fun i hi => (regs i).trans (k.2 i hi)⟩
    simp only [savedRegisters,regs];exact k.1
  · rw [mem2];exact RandomBlock.store_load _ _ _

end Libp2p.Shuffle.RISCV64
