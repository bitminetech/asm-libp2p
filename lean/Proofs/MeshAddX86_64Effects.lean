import Proofs.MsPutX86_64Steps
import Proofs.OnStreamCloseX86_64Steps
import Proofs.VarintPutX86_64
import Models.MeshAddX86_64
import Proofs.ShellSizeX86_64Steps
import Proofs.ShellAddressX86_64Steps

namespace Libp2p.MeshAdd.X86_64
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

def effect (i : Fin 28) (s : Cpu) : Cpu :=
  let p := s.regs.rsp
  match i.val with
  | 0 => ((s.setFlags (Flags.sub .q p 8 s.flags)).setReg .q .rsp (p-8)).setRip (s.rip+4)
  | 1 => load s .rax s.regs.rsi 3
  | 2 => load s .rcx (s.regs.rsi+8) 4
  | 3 => load s .rdx (s.regs.rsi+16) 4
  | 4 => load s .r8 (s.regs.rdi+1352) 7
  | 5 => ShellSize.X86_64.multiplied s .r8 s.regs.r8 s.regs.rax 4
  | 6 => plus s .r8 s.regs.r8 s.regs.rcx 3
  | 7 => ShellSize.X86_64.multiplied s .r8 s.regs.r8 64 4
  | 8 => plus s .r8 s.regs.r8 (s.mem.readSize .q (s.regs.rdi+1360)) 7
  | 9 => plus s .r8 s.regs.r8 s.regs.rdi 3
  | 10 => ShellSize.X86_64.multiplied s .r9 s.regs.rax 184 7
  | 11 => plus s .r9 s.regs.r9 (s.mem.readSize .q (s.regs.rdi+1328)) 7
  | 12 => ShellSize.X86_64.multiplied s .r10 s.regs.rcx 456 7
  | 13 => plus s .r10 s.regs.r10 (s.mem.readSize .q (s.regs.rdi+1344)) 7
  | 14 => (s.setReg .q .r11 s.regs.r10).setRip (s.rip+3)
  | 15 => plus s .r11 s.regs.r11 s.regs.rdi 3
  | 16 => load s .rax s.regs.r8 3
  | 17 =>
    let v := s.regs.rax ||| 2
    ((s.undefBit.2.setFlags (Flags.logic .q v s.undefBit.1 s.flags)).setReg .q .rax v).setRip (s.rip+4)
  | 18 => load s .rcx (s.regs.r11+288) 7
  | 19 => plus s .rcx s.regs.rcx 1 4
  | 20 => store s s.regs.r8 s.regs.rax 3
  | 21 => store s (s.regs.r8+8) s.regs.rdx 4
  | 22 => store s (s.regs.r11+288) s.regs.rcx 7
  | 23 => store s (s.regs.rsi+40) s.regs.r9 4
  | 24 => store s (s.regs.rsi+48) s.regs.r10 4
  | 25 => callEffect (-11226) s
  | 26 => plus s .rsp p 8 4
  | _ => (s.setReg .q .rsp (p + 8)).setRip (s.mem.readSize .q p)

@[simp] theorem fin0 : (0 : Fin 28).val = 0 := rfl
@[simp] theorem fin1 : (1 : Fin 28).val = 1 := rfl
@[simp] theorem fin2 : (2 : Fin 28).val = 2 := rfl
@[simp] theorem fin3 : (3 : Fin 28).val = 3 := rfl
@[simp] theorem fin4 : (4 : Fin 28).val = 4 := rfl
@[simp] theorem fin5 : (5 : Fin 28).val = 5 := rfl
@[simp] theorem fin6 : (6 : Fin 28).val = 6 := rfl
@[simp] theorem fin7 : (7 : Fin 28).val = 7 := rfl
@[simp] theorem fin8 : (8 : Fin 28).val = 8 := rfl
@[simp] theorem fin9 : (9 : Fin 28).val = 9 := rfl
@[simp] theorem fin10 : (10 : Fin 28).val = 10 := rfl
@[simp] theorem fin11 : (11 : Fin 28).val = 11 := rfl
@[simp] theorem fin12 : (12 : Fin 28).val = 12 := rfl
@[simp] theorem fin13 : (13 : Fin 28).val = 13 := rfl
@[simp] theorem fin14 : (14 : Fin 28).val = 14 := rfl
@[simp] theorem fin15 : (15 : Fin 28).val = 15 := rfl
@[simp] theorem fin16 : (16 : Fin 28).val = 16 := rfl
@[simp] theorem fin17 : (17 : Fin 28).val = 17 := rfl
@[simp] theorem fin18 : (18 : Fin 28).val = 18 := rfl
@[simp] theorem fin19 : (19 : Fin 28).val = 19 := rfl
@[simp] theorem fin20 : (20 : Fin 28).val = 20 := rfl
@[simp] theorem fin21 : (21 : Fin 28).val = 21 := rfl
@[simp] theorem fin22 : (22 : Fin 28).val = 22 := rfl
@[simp] theorem fin23 : (23 : Fin 28).val = 23 := rfl
@[simp] theorem fin24 : (24 : Fin 28).val = 24 := rfl
@[simp] theorem fin25 : (25 : Fin 28).val = 25 := rfl
@[simp] theorem fin26 : (26 : Fin 28).val = 26 := rfl
@[simp] theorem fin27 : (27 : Fin 28).val = 27 := rfl

theorem wordMask (v : Val) : v &&& 0xffffffffffffffff#64 = v := BitVec.and_allOnes

macro "check_mesh_add_step" : tactic =>
  `(tactic| simp [step, Cpu.stopped, *, Op.lockIllegal, Operand.locked,
      show imulrEncodable .q = true by decide, wellFormed2, Operand.isMem, Cpu.readOperand,
      Cpu.writeOperand, Cpu.getReg, Cpu.readMem, Ea.addr, Ea.offset, Regs.get,
      effect,plus, VarintPut.X86_64.write_byte, callEffect, Cpu.push, load, store, Flags.shiftCount, Flags.addResult, Flags.subResult,
      BitVec.zero_sub, BitVec.and_self, Value.sar, Value.trunc, Size.mask, BitVec.and_allOnes, wordMask,
      Value.signExt, BitVec.signExtend_eq, Cpu.writeMem, Scale.toVal, Flags.inc, Flags.dec,
      ShellSize.X86_64.imul_low, ShellSize.X86_64.multiplied, BitVec.add_assoc])

end Libp2p.MeshAdd.X86_64
