import Proofs.MsPutX86_64Steps
import Proofs.OnStreamCloseX86_64Steps
import Proofs.VarintPutX86_64
import Models.PruneToX86_64
import Proofs.ShellSizeX86_64Steps
import Proofs.ShellAddressX86_64Steps

namespace Libp2p.PruneTo.X86_64
open X86
set_option linter.unusedSimpArgs false

def load (s : Cpu) (d : GPR) (p n : Val) : Cpu :=
  (s.setReg .q d (s.mem.readSize .q p)).setRip (s.rip + n)

def store (s : Cpu) (p v n : Val) : Cpu :=
  ({s with mem := s.mem.writeSize .q p v} : Cpu).setRip (s.rip + n)

def callEffect (callDelta : Val) (s : Cpu) : Cpu :=
  ({ s.setReg .q .rsp (s.regs.rsp - 8) with
    mem := s.mem.writeSize .q (s.regs.rsp - 8) (s.rip + 5) } : Cpu).setRip
    (s.rip + 5 + callDelta)

def plus (s : Cpu) (d : GPR) (a v n : Word) :=
  ((s.setFlags (Flags.add .q a v s.flags)).setReg .q d (a+v)).setRip (s.rip+n)

def effect (i : Fin 32) (s : Cpu) : Cpu :=
  let p := s.regs.rsp
  match i.val with
  | 0 => ((s.setFlags (Flags.sub .q p 104 s.flags)).setReg .q .rsp (p-104)).setRip (s.rip+4)
  | 1 => store s p s.regs.rdi 4
  | 2 => load s .rax s.regs.rsi 3
  | 3 => load s .rcx (s.regs.rsi+8) 4
  | 4 => load s .rdx (s.regs.rsi+16) 4
  | 5 => load s .r8 (s.regs.rdi+1352) 7
  | 6 => ShellSize.X86_64.multiplied s .r8 s.regs.r8 s.regs.rax 4
  | 7 => plus s .r8 s.regs.r8 s.regs.rcx 3
  | 8 => ShellSize.X86_64.multiplied s .r8 s.regs.r8 64 4
  | 9 => plus s .r8 s.regs.r8 (s.mem.readSize .q (s.regs.rdi+1360)) 7
  | 10 => plus s .r8 s.regs.r8 s.regs.rdi 3
  | 11 => ShellSize.X86_64.multiplied s .r9 s.regs.rax 184 7
  | 12 => plus s .r9 s.regs.r9 (s.mem.readSize .q (s.regs.rdi+1328)) 7
  | 13 => ShellSize.X86_64.multiplied s .r10 s.regs.rcx 456 7
  | 14 => plus s .r10 s.regs.r10 (s.mem.readSize .q (s.regs.rdi+1344)) 7
  | 15 => load s .r11 (s.regs.rsi+24) 4
  | 16 => load s .rax (s.regs.r8+16) 4
  | 17 => plus s .rdx s.regs.rdx s.regs.r11 3
  | 18 => (s.setFlags (Flags.sub .q s.regs.rax s.regs.rdx s.flags)).setRip (s.rip+3)
  | 19 => (s.setReg .q .rdx (if Cc.a.eval s.flags then s.regs.rax else s.regs.rdx)).setRip (s.rip+4)
  | 20 => store s (s.regs.r8+16) s.regs.rdx 4
  | 21 => store s (p+64) s.regs.r9 5
  | 22 => store s (p+72) s.regs.r10 5
  | 23 => store s (p+16) s.regs.r11 5
  | 24 => (s.setReg .q .rdi (p+16)).setRip (s.rip+5)
  | 25 => (s.setReg .q .rsi (p+88)).setRip (s.rip+5)
  | 26 => callEffect (-191) s
  | 27 => load s .rdi p 4
  | 28 => (s.setReg .q .rsi (p+24)).setRip (s.rip+5)
  | 29 => callEffect (-7725) s
  | 30 => plus s .rsp p 104 4
  | _ => (s.setReg .q .rsp (p + 8)).setRip (s.mem.readSize .q p)

@[simp] theorem fin0 : (0 : Fin 32).val = 0 := rfl
@[simp] theorem fin1 : (1 : Fin 32).val = 1 := rfl
@[simp] theorem fin2 : (2 : Fin 32).val = 2 := rfl
@[simp] theorem fin3 : (3 : Fin 32).val = 3 := rfl
@[simp] theorem fin4 : (4 : Fin 32).val = 4 := rfl
@[simp] theorem fin5 : (5 : Fin 32).val = 5 := rfl
@[simp] theorem fin6 : (6 : Fin 32).val = 6 := rfl
@[simp] theorem fin7 : (7 : Fin 32).val = 7 := rfl
@[simp] theorem fin8 : (8 : Fin 32).val = 8 := rfl
@[simp] theorem fin9 : (9 : Fin 32).val = 9 := rfl
@[simp] theorem fin10 : (10 : Fin 32).val = 10 := rfl
@[simp] theorem fin11 : (11 : Fin 32).val = 11 := rfl
@[simp] theorem fin12 : (12 : Fin 32).val = 12 := rfl
@[simp] theorem fin13 : (13 : Fin 32).val = 13 := rfl
@[simp] theorem fin14 : (14 : Fin 32).val = 14 := rfl
@[simp] theorem fin15 : (15 : Fin 32).val = 15 := rfl
@[simp] theorem fin16 : (16 : Fin 32).val = 16 := rfl
@[simp] theorem fin17 : (17 : Fin 32).val = 17 := rfl
@[simp] theorem fin18 : (18 : Fin 32).val = 18 := rfl
@[simp] theorem fin19 : (19 : Fin 32).val = 19 := rfl
@[simp] theorem fin20 : (20 : Fin 32).val = 20 := rfl
@[simp] theorem fin21 : (21 : Fin 32).val = 21 := rfl
@[simp] theorem fin22 : (22 : Fin 32).val = 22 := rfl
@[simp] theorem fin23 : (23 : Fin 32).val = 23 := rfl
@[simp] theorem fin24 : (24 : Fin 32).val = 24 := rfl
@[simp] theorem fin25 : (25 : Fin 32).val = 25 := rfl
@[simp] theorem fin26 : (26 : Fin 32).val = 26 := rfl
@[simp] theorem fin27 : (27 : Fin 32).val = 27 := rfl
@[simp] theorem fin28 : (28 : Fin 32).val = 28 := rfl
@[simp] theorem fin29 : (29 : Fin 32).val = 29 := rfl
@[simp] theorem fin30 : (30 : Fin 32).val = 30 := rfl
@[simp] theorem fin31 : (31 : Fin 32).val = 31 := rfl

theorem wordMask (v : Val) : v &&& 0xffffffffffffffff#64 = v := BitVec.and_allOnes

macro "check_prune_to_step" : tactic =>
  `(tactic| simp [step, Cpu.stopped, *, Op.lockIllegal, Operand.locked,
      show imulrEncodable .q = true by decide, wellFormed2, Operand.isMem, Cpu.readOperand,
      Cpu.writeOperand, Cpu.getReg, Cpu.readMem, Ea.addr, Ea.offset, Regs.get,
      effect,plus, VarintPut.X86_64.write_byte, callEffect, Cpu.push, load, store, Flags.shiftCount, Flags.addResult, Flags.subResult,
      BitVec.zero_sub, BitVec.and_self, Value.sar, Value.trunc, Size.mask, BitVec.and_allOnes, wordMask,
      Value.signExt, BitVec.signExtend_eq, Cpu.writeMem, Scale.toVal, Flags.inc, Flags.dec,
      ShellSize.X86_64.imul_low, ShellSize.X86_64.multiplied, BitVec.add_assoc])

end Libp2p.PruneTo.X86_64
