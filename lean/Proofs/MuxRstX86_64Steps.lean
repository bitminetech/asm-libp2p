import Requirements.MuxRstX86_64
import Proofs.ShellSizeX86_64Steps
import X86.Theorems

namespace Libp2p.MuxRst.X86_64
open X86
open Libp2p.ShellSize.X86_64 (mov_load mov_store return_step conditional_branch checked_branch)

set_option linter.unusedSimpArgs false

def slotOperand (s : Cpu) : Val := s.regs.rdi + s.regs.rdx * 4 + 8

def effect (i : Fin 9) (s : Cpu) : Cpu :=
  match i.val with
  | 0 => (s.setReg .q .rdx (s.mem.readSize .q s.regs.rdi)).setRip (s.rip + 3)
  | 1 => (s.setFlags (Flags.sub .q s.regs.rdx 6 s.flags)).setRip (s.rip + 4)
  | 2 => if Cc.eval .ae s.flags then s.setRipChecked (s.rip + 2 + 12) else s.setRip (s.rip + 2)
  | 3 => (s.setReg .d .rsi (s.mem.readSize .d s.regs.rsi)).setRip (s.rip + 2)
  | 4 => ({s with mem := s.mem.writeSize .d (slotOperand s) (Value.trunc .d s.regs.rsi)} : Cpu).setRip (s.rip + 4)
  | 5 => ((s.setFlags (Flags.inc .q s.regs.rdx s.flags)).setReg .q .rdx (s.regs.rdx + 1)).setRip (s.rip + 3)
  | 6 => ({s with mem := s.mem.writeSize .q s.regs.rdi s.regs.rdx} : Cpu).setRip (s.rip + 3)
  | 7 => ((s.undefBit.2.setFlags (Flags.logic .d 0 s.undefBit.1 s.flags)).setReg .d .rax 0).setRip (s.rip + 2)
  | _ => (s.setReg .q .rsp (s.regs.rsp + 8)).setRip (s.mem.readSize .q s.regs.rsp)

private theorem wordMask (v : Val) : v &&& 0xffffffffffffffff#64 = v := BitVec.and_allOnes

set_option maxHeartbeats 3500000 in
theorem instruction_effect (i : Fin 9) (s : Cpu) (running : s.ms = none)
    (returning : i.val = 8 → canonical (s.mem.readSize .q s.regs.rsp) = true) :
    step instructions[i.val] s = effect i s := by
  obtain ⟨i, bound⟩ := i
  have choices : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 := by omega
  rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try
    simp [instructions, sites, step, Cpu.stopped, running, Op.lockIllegal, Operand.locked,
      show imulrEncodable .d = true by decide, wellFormed2, Operand.isMem, Cpu.readOperand,
      Cpu.writeOperand, Cpu.getReg, Cpu.readMem, Ea.addr, Ea.offset, Regs.get,
      effect, slotOperand, Flags.inc, Flags.addResult, Flags.subResult,
      BitVec.zero_sub, Value.sar, Value.trunc, Flags.shiftCount, Size.mask, BitVec.and_allOnes, wordMask,
      Value.signExt, BitVec.signExtend_eq, Cpu.writeMem, Scale.toVal]
  · simp [returning rfl, Cpu.setRip, Cpu.setReg, running]
end Libp2p.MuxRst.X86_64

namespace Libp2p.MuxRst.X86_64

open X86

theorem truncate_reset (v : ResetWord) : Value.trunc .d (v.setWidth 64) = v.setWidth 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i inside
  rw [Value.trunc_getLsbD]
  simp only [Size.bits, BitVec.getLsbD_setWidth, decide_eq_true inside, Bool.true_and]
  have bounded (bit : v.getLsbD i = true) : i < 32 := by
    by_cases fit : i < 32
    · exact fit
    have large : 32 ≤ i := by omega
    have zero : v.getLsbD i = false := Nat.testBit_lt_two_pow
      (Nat.lt_of_lt_of_le v.isLt (Nat.pow_le_pow_right (by decide : 0 < 2) large))
    simp [zero] at bit
  cases bit : v.getLsbD i <;> simp [bit, bounded]

end Libp2p.MuxRst.X86_64
