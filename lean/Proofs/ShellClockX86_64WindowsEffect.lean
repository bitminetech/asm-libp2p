import Models.ShellClockX86_64Windows

namespace Libp2p.ShellClock.X86_64.Windows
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
  | 0 => ((s.setFlags (Flags.sub .q s.regs.rsp 40 s.flags)).setReg .q .rsp (s.regs.rsp-40)).setRip (s.rip+4)
  | 1 => ({s with mem := s.mem.writeSize .q (s.regs.rsp+32) s.regs.rdi} : Cpu).setRip (s.rip+5)
  | 2 => (s.setReg .q .rcx (s.regs.rdi+8)).setRip (s.rip+4)
  | 3 => ({s.setReg .q .rsp (s.regs.rsp-8) with
      mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5)} : Cpu).setRip (s.rip+5+232574)
  | 4 => (s.undefBit.2.setFlags (Flags.logic .d (s.regs.rax &&& 4294967295) s.undefBit.1 s.flags)).setRip (s.rip+2)
  | 5 => if Cc.eval .e s.flags then s.setRipChecked (s.rip+6+132) else s.setRip (s.rip+6)
  | 6 => (s.setReg .q .rdi (s.mem.readSize .q (s.regs.rsp+32))).setRip (s.rip+5)
  | 7 => (s.setReg .q .rcx (s.regs.rdi+16)).setRip (s.rip+4)
  | 8 => ({s.setReg .q .rsp (s.regs.rsp-8) with
      mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5)} : Cpu).setRip (s.rip+5+232568)
  | 9 => (s.undefBit.2.setFlags (Flags.logic .d (s.regs.rax &&& 4294967295) s.undefBit.1 s.flags)).setRip (s.rip+2)
  | 10 => if Cc.eval .e s.flags then s.setRipChecked (s.rip+2+114) else s.setRip (s.rip+2)
  | 11 => (s.setReg .q .rdi (s.mem.readSize .q (s.regs.rsp+32))).setRip (s.rip+5)
  | 12 => (s.setReg .q .rax (s.mem.readSize .q (s.regs.rdi+8))).setRip (s.rip+4)
  | 13 => (s.setReg .d .rcx 1000000).setRip (s.rip+5)
  | 14 => mulStep s s.regs.rcx (s.rip+3)
  | 15 => divStep s (s.mem.readSize .q (s.regs.rdi+16)) (s.rip+4)
  | 16 => ({s with mem := s.mem.writeSize .q (s.regs.rdi+40) s.regs.rax} : Cpu).setRip (s.rip+4)
  | 17 => ((s.undefBit.2.setFlags (Flags.logic .d 0 s.undefBit.1 s.flags)).setReg .d .rdx 0).setRip (s.rip+2)
  | 18 => (s.setReg .d .rcx 1000).setRip (s.rip+5)
  | 19 => divStep s s.regs.rcx (s.rip+3)
  | 20 => ({s with mem := s.mem.writeSize .q (s.regs.rdi) s.regs.rax} : Cpu).setRip (s.rip+3)
  | 21 => (s.setReg .q .rcx (s.regs.rdi+8)).setRip (s.rip+4)
  | 22 => ({s.setReg .q .rsp (s.regs.rsp-8) with
      mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5)} : Cpu).setRip (s.rip+5+232485)
  | 23 => (s.setReg .q .rdi (s.mem.readSize .q (s.regs.rsp+32))).setRip (s.rip+5)
  | 24 => (s.setReg .q .rax (s.mem.readSize .q (s.regs.rdi+8))).setRip (s.rip+4)
  | 25 => (s.setReg .q .rcx 116444736000000000).setRip (s.rip+10)
  | 26 => ((s.setFlags (Flags.sub .q s.regs.rax s.regs.rcx s.flags)).setReg .q .rax (s.regs.rax-s.regs.rcx)).setRip (s.rip+3)
  | 27 => ((s.undefBit.2.setFlags (Flags.logic .d 0 s.undefBit.1 s.flags)).setReg .d .rdx 0).setRip (s.rip+2)
  | 28 => (s.setReg .d .rcx 10000000).setRip (s.rip+5)
  | 29 => divStep s s.regs.rcx (s.rip+3)
  | 30 => ({s with mem := s.mem.writeSize .q (s.regs.rdi+48) s.regs.rax} : Cpu).setRip (s.rip+4)
  | 31 => ((s.undefBit.2.setFlags (Flags.logic .d 0 s.undefBit.1 s.flags)).setReg .d .rcx 0).setRip (s.rip+2)
  | 32 => (s.setReg .q .rdx (s.regs.rdi+8)).setRip (s.rip+4)
  | 33 => (s.setReg .d .r8 32).setRip (s.rip+6)
  | 34 => (s.setReg .d .r9 2).setRip (s.rip+6)
  | 35 => ({s.setReg .q .rsp (s.regs.rsp-8) with
      mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5)} : Cpu).setRip (s.rip+5+232026)
  | 36 => (s.undefBit.2.setFlags (Flags.logic .d (s.regs.rax &&& 4294967295) s.undefBit.1 s.flags)).setRip (s.rip+2)
  | 37 => if Cc.eval .ne s.flags then s.setRipChecked (s.rip+2+4) else s.setRip (s.rip+2)
  | 38 => ((s.undefBit.2.setFlags (Flags.logic .d 0 s.undefBit.1 s.flags)).setReg .d .rax 0).setRip (s.rip+2)
  | 39 => s.setRipChecked (s.rip+2+5)
  | 40 => (s.setReg .d .rax 8).setRip (s.rip+5)
  | 41 => ((s.setFlags (Flags.add .q s.regs.rsp 40 s.flags)).setReg .q .rsp (s.regs.rsp+40)).setRip (s.rip+4)
  | 42 => (s.setReg .q .rsp (s.regs.rsp+8)).setRip (s.mem.readSize .q s.regs.rsp)
  | _ => s

theorem retire (i : Fin 43) (s : Cpu) (running : s.ms = none)
    (c3 : i.val = 3 → canonical (s.rip+5+232574) = true)
    (c8 : i.val = 8 → canonical (s.rip+5+232568) = true)
    (c22 : i.val = 22 → canonical (s.rip+5+232485) = true)
    (c35 : i.val = 35 → canonical (s.rip+5+232026) = true)
    (returning : i.val = 42 → canonical (s.mem.readSize .q s.regs.rsp) = true) :
    X86.step instructions[i.val]! s = effect s i.val := by
  obtain ⟨i,hi⟩ := i
  have idx : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 ∨ i = 36 ∨ i = 37 ∨ i = 38 ∨ i = 39 ∨ i = 40 ∨ i = 41 ∨ i = 42 := by omega
  rcases idx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp [BitVec.add_assoc] at c3 c8 c22 c35 returning
    simp [instructions,sites,X86.step,divStep,mulStep,Cpu.mdHi, Cpu.stopped, running, Op.lockIllegal, Operand.locked, wellFormed2,
      Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.readMem, Ea.addr, Ea.offset,
      Regs.get, effect, Cpu.push, Cpu.setRip, Cpu.writeMem, Flags.addResult, Flags.subResult,
      BitVec.zero_sub, Value.trunc, Size.mask, BitVec.and_allOnes, Value.signExt, BitVec.signExtend_eq,
      Scale.toVal, BitVec.mul_comm, BitVec.add_assoc, c3, c8, c22, c35, returning]
  all_goals try simp only [BitVec.and_assoc,show (18446744073709551615#64) = BitVec.allOnes 64 by decide,
    BitVec.and_allOnes, BitVec.xor_self, BitVec.and_self]
  all_goals try simp [Cpu.setReg]
  all_goals try rfl

end Libp2p.ShellClock.X86_64.Windows
