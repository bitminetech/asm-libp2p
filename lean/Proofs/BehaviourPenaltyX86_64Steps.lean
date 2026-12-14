import Models.BehaviourPenaltyX86_64
import X86.Theorems
import Proofs.ShellSizeX86_64Steps

namespace Libp2p.BehaviourPenalty.X86_64

open X86

def Masked (s : Cpu) : Prop := (s.mxcsr >>> 7) &&& 0x3f#32 = 0x3f#32

theorem masked_simd (s : Cpu) (masked : Masked s) (flags : BitVec 32) (k : Cpu → Cpu) :
    s.withSimd flags k = k { s with mxcsr := s.mxcsr ||| flags } := by
  unfold Cpu.withSimd
  have blocked : flags &&& ~~~(s.mxcsr >>> 7) &&& 0x3f#32 = 0#32 := by
    have law (m f : BitVec 32) (full : m &&& 0x3f#32 = 0x3f#32) :
        f &&& ~~~m &&& 0x3f#32 = 0#32 := by
      calc
        f &&& ~~~m &&& 0x3f#32 = f &&& (~~~m &&& 0x3f#32) := BitVec.and_assoc _ _ _
        _ = f &&& (~~~m &&& (m &&& 0x3f#32)) := by rw [full]
        _ = 0 := by rw [← BitVec.and_assoc (~~~m) m]; simp
    exact law _ _ masked
  rw [blocked]
  rfl

def convertCount (s : Cpu) : Cpu :=
  let result := cvtsi2Low true true (mxcsrRC s.mxcsr) (s.getXmm .x1) (s.getReg .q .rax)
  ({s with mxcsr := s.mxcsr ||| result.2} : Cpu).setXmm .x1 result.1 |>.setRip (s.rip + 5)

def add (s : Cpu) (dst src : XmmReg) : Cpu :=
  let result := varithLow .add .q (mxcsrRC s.mxcsr) (s.getXmm dst) ((s.getXmm src).setWidth 64)
  ({s with mxcsr := s.mxcsr ||| result.2} : Cpu).setXmm dst result.1 |>.setRip (s.rip + 4)

theorem convert_step (s : Cpu) (running : s.ms = none) (masked : Masked s) :
    step ⟨.vcvtsi2 true true .x1 .rax, 5⟩ s = convertCount s := by
  simp only [step, Cpu.stopped, running, Option.isSome_none, Bool.false_eq_true, if_false,
    Op.lockIllegal, Op.anyLocked, Bool.false_and, if_pos True.intro, convertCount, masked_simd _ masked]
  rfl

theorem add_step (s : Cpu) (dst src : XmmReg) (running : s.ms = none) (masked : Masked s) :
    step ⟨.varith .add .q dst src, 4⟩ s = add s dst src := by
  simp only [step, Cpu.stopped, running, Option.isSome_none, Bool.false_eq_true, if_false,
    Op.lockIllegal, add, masked_simd _ masked]
  rfl

theorem load_counter (s : Cpu) (running : s.ms = none) :
    step instructions[11] s =
      (s.setXmm .x0 ((s.mem.readSize .q s.regs.rdi).setWidth 128)).setRip (s.rip + 4) := by
  change step ⟨.vmovsld .q .x0 {base := some .rdi}, 4⟩ s = _
  simp [step, Cpu.stopped, running, Op.lockIllegal, Ea.addr, Ea.offset, Regs.get, Cpu.readMem]

theorem store_counter (s : Cpu) (running : s.ms = none) :
    step instructions[13] s =
      ({s with mem := s.mem.writeSize .q s.regs.rdi ((s.getXmm .x0).setWidth 64)} : Cpu).setRip (s.rip + 4) := by
  change step ⟨.vmovsst .q {base := some .rdi} .x0, 4⟩ s = _
  simp [step, Cpu.stopped, running, Op.lockIllegal, Ea.addr, Ea.offset, Regs.get, Cpu.writeMem]

def keepLowBit (s : Cpu) : Cpu :=
  let result := s.regs.rcx &&& 1
  ((s.undefBit.2.setFlags (Flags.logic .d result s.undefBit.1 s.flags)).setReg .d .rcx result)
    |>.setRip (s.rip + 3)

theorem keepLowBit_step (s : Cpu) (running : s.ms = none) :
    step instructions[6] s = keepLowBit s := by
  change step ⟨.bin .and .d (.reg .rcx) (.imm 1), 3⟩ s = _
  simp [step, Cpu.stopped, running, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.writeOperand, Cpu.getReg, Regs.get, keepLowBit, Value.trunc, Size.mask]
  have low : s.regs.rcx &&& 4294967295#64 &&& 1#64 &&& 4294967295#64 = s.regs.rcx &&& 1#64 := by
    rw [BitVec.and_assoc s.regs.rcx, BitVec.and_assoc s.regs.rcx]
    rfl
  rw [low]

def shiftHalf (s : Cpu) : Cpu :=
  let x := s.regs.rax
  let res := x >>> (1 : Nat)
  let (cfU, s1) := s.undefBit
  let (ofU, s2) := s1.undefBit
  let (afU, s3) := s2.undefBit
  ((s3.setFlags (Flags.shiftFlags .shr .q x res 1 cfU ofU afU s3.flags)).setReg .q .rax res)
    |>.setRip (s.rip + 3)

theorem shiftHalf_step (s : Cpu) (running : s.ms = none) :
    step instructions[7] s = shiftHalf s := by
  change step ⟨.shift .shr .q (.reg .rax) (.imm8 1), 3⟩ s = _
  simp [step, Cpu.stopped, running, Op.lockIllegal, Flags.shiftCount, Cpu.readOperand,
    Cpu.writeOperand, Regs.get, Cpu.getReg, shiftHalf]

def jamLowBit (s : Cpu) : Cpu :=
  let result := s.regs.rax ||| s.regs.rcx
  ((s.undefBit.2.setFlags (Flags.logic .q result s.undefBit.1 s.flags)).setReg .q .rax result)
    |>.setRip (s.rip + 3)

theorem jamLowBit_step (s : Cpu) (running : s.ms = none) :
    step instructions[8] s = jamLowBit s := by
  change step ⟨.bin .or .q (.reg .rax) (.reg .rcx), 3⟩ s = _
  simp [step, Cpu.stopped, running, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.writeOperand, Cpu.getReg, Regs.get, jamLowBit]

theorem test_sign (s : Cpu) :
    Cc.eval .s (Libp2p.ShellSize.X86_64.testZero s .rax 3).flags = s.regs.rax.msb := by
  simp [Cc.eval, Libp2p.ShellSize.X86_64.testZero, Flags.logic, Flags.fromResult, Regs.get,
    Value.msb, Size.signBit, BitVec.msb, BitVec.getMsbD, BitVec.getLsbD_eq_getElem]

theorem jump_step (s : Cpu) (running : s.ms = none)
    (canonicalTarget : canonical (s.rip + 23#64) = true) :
    step instructions[4] s = s.setRip (s.rip + 23#64) := by
  change step ⟨.jmp (.rel 21), 2⟩ s = _
  have target : s.rip + 2#64 + 21#64 = s.rip + 23#64 := by
    rw [BitVec.add_assoc]
    rfl
  simp [step, Cpu.stopped, running, Op.lockIllegal, target, Cpu.setRipChecked, Cpu.setRip, canonicalTarget]

end Libp2p.BehaviourPenalty.X86_64
