import Proofs.HandleX86_64Steps
import Proofs.VarintGetX86_64Payload
import Proofs.OnStreamCloseX86_64Steps
import Proofs.VarintPutX86_64
import Models.CandidatesX86_64
import Proofs.ShellSizeX86_64Steps
import Proofs.ShellAddressX86_64Steps

namespace Libp2p.Candidates.X86_64
open X86
set_option linter.unusedSimpArgs false

open OnStreamClose.X86_64 (cmp branch zero)

def load (s : Cpu) (d : GPR) (p n : Val) : Cpu :=
  (s.setReg .q d (s.mem.readSize .q p)).setRip (s.rip + n)

def store (s : Cpu) (p v n : Val) : Cpu :=
  ({s with mem := s.mem.writeSize .q p v} : Cpu).setRip (s.rip + n)

def restart (s : Cpu) := s.setRipChecked (s.rip+5+18446744073709551245)

def effect (i : Fin 86) (s : Cpu) : Cpu :=
  if i.val = 82 then restart s else match i.val with
  | 0 => (s.setReg .d .r8 0).setRip (s.rip+6)
  | 1 => (s.setReg .d .r9 0).setRip (s.rip+6)
  | 2 => load s .rax (s.regs.rdx) 3
  | 3 => (s.setFlags (Flags.sub .q s.regs.r8 s.regs.rax s.flags)).setRip (s.rip+3)
  | 4 => if Cc.eval .ae s.flags then s.setRipChecked (s.rip+6+359) else s.setRip (s.rip+6)
  | 5 => (s.setReg .d .r10 (s.mem.readSize .d (s.regs.rdi + 4))).setRip (s.rip+4)
  | 6 => (s.setFlags (Flags.sub .q s.regs.r10 1 s.flags)).setRip (s.rip+4)
  | 7 => if Cc.eval .ne s.flags then s.setRipChecked (s.rip+6+322) else s.setRip (s.rip+6)
  | 8 => load s .r10 (s.regs.rdi+72) 4
  | 9 => (s.undefBit.2.setFlags (Flags.logic .q (s.regs.r10 &&& 2) s.undefBit.1 s.flags)).setRip (s.rip+7)
  | 10 => if Cc.eval .e s.flags then s.setRipChecked (s.rip+6+305) else s.setRip (s.rip+6)
  | 11 => load s .r11 (s.regs.rdi+80) 4
  | 12 => (s.setFlags (Flags.sub .q s.regs.r11 18446744073709551615 s.flags)).setRip (s.rip+4)
  | 13 => if Cc.eval .e s.flags then s.setRipChecked (s.rip+6+291) else s.setRip (s.rip+6)
  | 14 => load s .r11 (s.regs.rdx+16) 4
  | 15 => (s.undefBit.2.setFlags (Flags.logic .q (s.regs.r11 &&& 512) s.undefBit.1 s.flags)).setRip (s.rip+7)
  | 16 => if Cc.eval .e s.flags then s.setRipChecked (s.rip+2+13) else s.setRip (s.rip+2)
  | 17 => (s.undefBit.2.setFlags (Flags.logic .q (s.regs.r10 &&& 1) s.undefBit.1 s.flags)).setRip (s.rip+7)
  | 18 => if Cc.eval .e s.flags then s.setRipChecked (s.rip+6+265) else s.setRip (s.rip+6)
  | 19 => load s .r10 (s.regs.rsi) 3
  | 20 => load s .r11 (s.regs.rdx+16) 4
  | 21 => ((s.undefBit.2.setFlags (Flags.logic .q (s.regs.r11 ||| 1) s.undefBit.1 s.flags)).setReg .q .r11 (s.regs.r11 ||| 1)).setRip (s.rip+4)
  | 22 => ((s.undefBit.2.setFlags (Flags.logic .q (s.regs.r11 &&& 255) s.undefBit.1 s.flags)).setReg .q .r11 (s.regs.r11 &&& 255)).setRip (s.rip+7)
  | 23 => (s.setReg .q .rax s.regs.r10).setRip (s.rip+3)
  | 24 => ((s.undefBit.2.setFlags (Flags.logic .q (s.regs.rax &&& s.regs.r11) s.undefBit.1 s.flags)).setReg .q .rax (s.regs.rax &&& s.regs.r11)).setRip (s.rip+3)
  | 25 => (s.setFlags (Flags.sub .q s.regs.rax s.regs.r11 s.flags)).setRip (s.rip+3)
  | 26 => if Cc.eval .ne s.flags then s.setRipChecked (s.rip+6+232) else s.setRip (s.rip+6)
  | 27 => load s .r11 (s.regs.rdx+24) 4
  | 28 => (s.setReg .q .rax s.regs.r11).setRip (s.rip+3)
  | 29 => ((s.undefBit.2.setFlags (Flags.logic .q (s.regs.rax &&& 255) s.undefBit.1 s.flags)).setReg .q .rax (s.regs.rax &&& 255)).setRip (s.rip+6)
  | 30 => (s.undefBit.2.setFlags (Flags.logic .q (s.regs.r10 &&& s.regs.rax) s.undefBit.1 s.flags)).setRip (s.rip+3)
  | 31 => if Cc.eval .ne s.flags then s.setRipChecked (s.rip+6+210) else s.setRip (s.rip+6)
  | 32 => (s.undefBit.2.setFlags (Flags.logic .q (s.regs.r11 &&& 256) s.undefBit.1 s.flags)).setRip (s.rip+7)
  | 33 => if Cc.eval .e s.flags then s.setRipChecked (s.rip+2+17) else s.setRip (s.rip+2)
  | 34 => load s .r10 (s.regs.rsi+16) 4
  | 35 => load s .r11 (s.regs.rdx+40) 4
  | 36 => (s.setFlags (Flags.sub .q s.regs.r11 s.regs.r10 s.flags)).setRip (s.rip+3)
  | 37 => if Cc.eval .b s.flags then s.setRipChecked (s.rip+6+184) else s.setRip (s.rip+6)
  | 38 => load s .r10 (s.regs.rdi+160) 7
  | 39 => (s.setReg .q .rax 9223372036854775808).setRip (s.rip+10)
  | 40 => (s.setFlags (Flags.sub .q s.regs.r10 s.regs.rax s.flags)).setRip (s.rip+3)
  | 41 => if Cc.eval .b s.flags then s.setRipChecked (s.rip+2+28) else s.setRip (s.rip+2)
  | 42 => (s.setReg .q .rax 18442240474082181120).setRip (s.rip+10)
  | 43 => (s.setFlags (Flags.sub .q s.regs.rax s.regs.r10 s.flags)).setRip (s.rip+3)
  | 44 => if Cc.eval .b s.flags then s.setRipChecked (s.rip+2+43) else s.setRip (s.rip+2)
  | 45 => (s.setReg .d .rax 0).setRip (s.rip+5)
  | 46 => ((s.setFlags (Flags.sub .q s.regs.rax s.regs.r10 s.flags)).setReg .q .rax (s.regs.rax-s.regs.r10)).setRip (s.rip+3)
  | 47 => (s.setReg .q .r10 s.regs.rax).setRip (s.rip+3)
  | 48 => s.setRipChecked (s.rip+2+37)
  | 49 => (s.setReg .q .rax 9218868437227405312).setRip (s.rip+10)
  | 50 => (s.setFlags (Flags.sub .q s.regs.rax s.regs.r10 s.flags)).setRip (s.rip+3)
  | 51 => if Cc.eval .b s.flags then s.setRipChecked (s.rip+2+15) else s.setRip (s.rip+2)
  | 52 => (s.setReg .q .rax 9223372036854775808).setRip (s.rip+10)
  | 53 => ((s.setFlags (Flags.add .q s.regs.r10 s.regs.rax s.flags)).setReg .q .r10 (s.regs.r10+s.regs.rax)).setRip (s.rip+3)
  | 54 => s.setRipChecked (s.rip+2+7)
  | 55 => (s.setReg .q .r10 18446744073709551615).setRip (s.rip+7)
  | 56 => load s .r11 (s.regs.rdx+32) 4
  | 57 => (s.setReg .q .rax 9223372036854775808).setRip (s.rip+10)
  | 58 => (s.setFlags (Flags.sub .q s.regs.r11 s.regs.rax s.flags)).setRip (s.rip+3)
  | 59 => if Cc.eval .b s.flags then s.setRipChecked (s.rip+2+28) else s.setRip (s.rip+2)
  | 60 => (s.setReg .q .rax 18442240474082181120).setRip (s.rip+10)
  | 61 => (s.setFlags (Flags.sub .q s.regs.rax s.regs.r11 s.flags)).setRip (s.rip+3)
  | 62 => if Cc.eval .b s.flags then s.setRipChecked (s.rip+2+43) else s.setRip (s.rip+2)
  | 63 => (s.setReg .d .rax 0).setRip (s.rip+5)
  | 64 => ((s.setFlags (Flags.sub .q s.regs.rax s.regs.r11 s.flags)).setReg .q .rax (s.regs.rax-s.regs.r11)).setRip (s.rip+3)
  | 65 => (s.setReg .q .r11 s.regs.rax).setRip (s.rip+3)
  | 66 => s.setRipChecked (s.rip+2+37)
  | 67 => (s.setReg .q .rax 9218868437227405312).setRip (s.rip+10)
  | 68 => (s.setFlags (Flags.sub .q s.regs.rax s.regs.r11 s.flags)).setRip (s.rip+3)
  | 69 => if Cc.eval .b s.flags then s.setRipChecked (s.rip+2+15) else s.setRip (s.rip+2)
  | 70 => (s.setReg .q .rax 9223372036854775808).setRip (s.rip+10)
  | 71 => ((s.setFlags (Flags.add .q s.regs.r11 s.regs.rax s.flags)).setReg .q .r11 (s.regs.r11+s.regs.rax)).setRip (s.rip+3)
  | 72 => s.setRipChecked (s.rip+2+7)
  | 73 => (s.setReg .q .r11 0).setRip (s.rip+7)
  | 74 => (s.setFlags (Flags.sub .q s.regs.r10 s.regs.r11 s.flags)).setRip (s.rip+3)
  | 75 => if Cc.eval .b s.flags then s.setRipChecked (s.rip+2+8) else s.setRip (s.rip+2)
  | 76 => ({s with mem := s.mem.writeSize .d (s.regs.rcx + s.regs.r9 * 4) (Value.trunc .d s.regs.r8)} : Cpu).setRip (s.rip+4)
  | 77 => ((s.setFlags (Flags.add .q s.regs.r9 1 s.flags)).setReg .q .r9 (s.regs.r9+1)).setRip (s.rip+4)
  | 78 => ((s.setFlags (Flags.add .q s.regs.r8 1 s.flags)).setReg .q .r8 (s.regs.r8+1)).setRip (s.rip+4)
  | 79 => ((s.setFlags (Flags.add .q s.regs.rdi 184 s.flags)).setReg .q .rdi (s.regs.rdi+184)).setRip (s.rip+7)
  | 80 => load s .rax (s.regs.rdx+8) 4
  | 81 => ((s.setFlags (Flags.add .q s.regs.rsi s.regs.rax s.flags)).setReg .q .rsi (s.regs.rsi+s.regs.rax)).setRip (s.rip+3)
  | 82 => s.setRipChecked (s.rip+5+18446744073709551245)
  | 83 => store s (s.regs.rdx) s.regs.r9 3
  | 84 => (s.setReg .d .rax 0).setRip (s.rip+5)
  | 85 => (s.setReg .q .rsp (s.regs.rsp+8)).setRip (s.mem.readSize .q s.regs.rsp)
  | _ => s

set_option maxRecDepth 1000000
set_option maxHeartbeats 1500000


theorem widthMask : 18446744073709551615#64 = BitVec.allOnes 64 := by decide

scoped macro "solveCandidatesStep " run:term : tactic => `(tactic| (have live := $run; simp [X86.step, Cpu.stopped, live, Op.lockIllegal, Operand.locked, wellFormed2,
    Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.readMem, Ea.addr, Ea.offset,
    Regs.get, effect, load, store,  zero, cmp, Cpu.push, Cpu.setRip, Cpu.writeMem,
    Flags.addResult, Flags.subResult, BitVec.zero_sub, Value.trunc, Size.mask,
    BitVec.and_allOnes, Value.signExt, BitVec.signExtend_eq, Scale.toVal, BitVec.mul_comm,
    BitVec.add_assoc]
    <;> try simp only [widthMask, BitVec.and_allOnes, BitVec.xor_self, BitVec.and_self, and_self, true_and]))

end Libp2p.Candidates.X86_64
