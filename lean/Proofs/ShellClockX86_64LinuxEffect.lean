import Models.ShellClockX86_64Linux

namespace Libp2p.ShellClock.X86_64.Linux
open X86
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 5200000
set_option maxRecDepth 16000

def mulStep (s : Cpu) (arg next : Val) :=
  let (lo,hi) := Value.mulPair .q s.regs.rax arg
  let carry := Value.mulOverflow .q s.regs.rax arg
  let (sf,w) := s.undefBit
  let (zf,x) := w.undefBit
  let (af,y) := x.undefBit
  let (pf,z) := y.undefBit
  ((z.setFlags (Flags.mulFlags carry sf zf af pf z.flags)).setMdPair .q lo hi).setRip next

def divStep (s : Cpu) (arg next : Val) :=
  match Value.divPairU .q s.regs.rdx s.regs.rax arg with
  | none => s.halt (.byDesign "div: #DE is the instruction's meaning at this divisor")
  | some (q,r) =>
    let (cf,t) := s.undefBit
    let (pf,u) := t.undefBit
    let (af,v) := u.undefBit
    let (zf,w) := v.undefBit
    let (sf,x) := w.undefBit
    let (ofl,y) := x.undefBit
    ((y.setFlags (Flags.divFlags cf pf af zf sf ofl y.flags)).setMdPair .q q r).setRip next

def effect (s : Cpu) : Nat → Cpu
  | 0 => (s.setReg .q .r9 s.regs.rdi).setRip (s.rip+3)
  | 1 => (s.setReg .d .rdi 1).setRip (s.rip+5)
  | 2 => (s.setReg .q .rsi (s.regs.r9+8)).setRip (s.rip+4)
  | 3 => (s.setReg .d .rax 228).setRip (s.rip+5)
  | 4 => (s.undefBit.2.setFlags (Flags.logic .q s.regs.rax s.undefBit.1 s.flags)).setRip (s.rip+3)
  | 5 => if Cc.eval .ne s.flags then s.setRipChecked (s.rip+2+97) else s.setRip (s.rip+2)
  | 6 => (s.setReg .q .rax (s.mem.readSize .q (s.regs.r9+8))).setRip (s.rip+4)
  | 7 => (s.setReg .d .rcx 1000000).setRip (s.rip+5)
  | 8 => mulStep s s.regs.rcx (s.rip+3)
  | 9 => (s.setReg .q .r8 s.regs.rax).setRip (s.rip+3)
  | 10 => (s.setReg .q .rax (s.mem.readSize .q (s.regs.r9+16))).setRip (s.rip+4)
  | 11 => ((s.undefBit.2.setFlags (Flags.logic .d 0 s.undefBit.1 s.flags)).setReg .d .rdx 0).setRip (s.rip+2)
  | 12 => (s.setReg .d .rcx 1000).setRip (s.rip+5)
  | 13 => divStep s s.regs.rcx (s.rip+3)
  | 14 => ((s.setFlags (Flags.add .q s.regs.rax s.regs.r8 s.flags)).setReg .q .rax (s.regs.rax+s.regs.r8)).setRip (s.rip+3)
  | 15 => ({s with mem := s.mem.writeSize .q (s.regs.r9+40) s.regs.rax} : Cpu).setRip (s.rip+4)
  | 16 => ((s.undefBit.2.setFlags (Flags.logic .d 0 s.undefBit.1 s.flags)).setReg .d .rdx 0).setRip (s.rip+2)
  | 17 => divStep s s.regs.rcx (s.rip+3)
  | 18 => ({s with mem := s.mem.writeSize .q (s.regs.r9) s.regs.rax} : Cpu).setRip (s.rip+3)
  | 19 => ((s.undefBit.2.setFlags (Flags.logic .d 0 s.undefBit.1 s.flags)).setReg .d .rdi 0).setRip (s.rip+2)
  | 20 => (s.setReg .q .rsi (s.regs.r9+8)).setRip (s.rip+4)
  | 21 => (s.setReg .d .rax 228).setRip (s.rip+5)
  | 22 => (s.undefBit.2.setFlags (Flags.logic .q s.regs.rax s.undefBit.1 s.flags)).setRip (s.rip+3)
  | 23 => if Cc.eval .ne s.flags then s.setRipChecked (s.rip+2+35) else s.setRip (s.rip+2)
  | 24 => (s.setReg .q .rax (s.mem.readSize .q (s.regs.r9+8))).setRip (s.rip+4)
  | 25 => ({s with mem := s.mem.writeSize .q (s.regs.r9+48) s.regs.rax} : Cpu).setRip (s.rip+4)
  | 26 => (s.setReg .q .rdi (s.regs.r9+8)).setRip (s.rip+4)
  | 27 => (s.setReg .d .rsi 32).setRip (s.rip+5)
  | 28 => ((s.undefBit.2.setFlags (Flags.logic .d 0 s.undefBit.1 s.flags)).setReg .d .rdx 0).setRip (s.rip+2)
  | 29 => (s.setReg .d .rax 318).setRip (s.rip+5)
  | 30 => (s.setFlags (Flags.sub .q s.regs.rax 32 s.flags)).setRip (s.rip+4)
  | 31 => if Cc.eval .ne s.flags then s.setRipChecked (s.rip+2+3) else s.setRip (s.rip+2)
  | 32 => ((s.undefBit.2.setFlags (Flags.logic .d 0 s.undefBit.1 s.flags)).setReg .d .rax 0).setRip (s.rip+2)
  | 33 => (s.setReg .q .rsp (s.regs.rsp+8)).setRip (s.mem.readSize .q s.regs.rsp)
  | 34 => (s.setReg .d .rax 8).setRip (s.rip+5)
  | 35 => (s.setReg .q .rsp (s.regs.rsp+8)).setRip (s.mem.readSize .q s.regs.rsp)
  | _ => s

theorem retire (i : Fin 36) (s : Cpu) (running : s.ms = none)
    (returning : (i.val = 33 ∨ i.val = 35) → canonical (s.mem.readSize .q s.regs.rsp) = true) :
    X86.step instructions[i.val]! s = effect s i.val := by
  obtain ⟨i,hi⟩ := i
  have idx : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 := by omega
  rcases idx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp [BitVec.add_assoc] at  returning
    simp [instructions,sites,X86.step,divStep,mulStep,Cpu.mdHi, Cpu.stopped, running, Op.lockIllegal, Operand.locked, wellFormed2,
      Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.readMem, Ea.addr, Ea.offset,
      Regs.get, effect, Cpu.push, Cpu.setRip, Cpu.writeMem, Flags.addResult, Flags.subResult,
      BitVec.zero_sub, Value.trunc, Size.mask, BitVec.and_allOnes, Value.signExt, BitVec.signExtend_eq,
      Scale.toVal, BitVec.mul_comm, BitVec.add_assoc, returning]
  all_goals try simp only [BitVec.and_assoc,show (18446744073709551615#64) = BitVec.allOnes 64 by decide,
    BitVec.and_allOnes, BitVec.xor_self, BitVec.and_self]
  all_goals try simp [Cpu.setReg]
  all_goals try rfl

end Libp2p.ShellClock.X86_64.Linux
