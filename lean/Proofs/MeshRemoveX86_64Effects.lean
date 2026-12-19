import Proofs.MsPutX86_64Steps
import Proofs.OnStreamCloseX86_64Steps
import Proofs.VarintPutX86_64
import Models.MeshRemoveX86_64
import Proofs.ShellSizeX86_64Steps
import Proofs.ShellAddressX86_64Steps

namespace Libp2p.MeshRemove.X86_64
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

def effect (i : Fin 14) (s : Cpu) : Cpu :=
  let p := s.regs.rsp
  match i.val with
  | 0 => ((s.setFlags (Flags.sub .q p 24 s.flags)).setReg .q .rsp (p-24)).setRip (s.rip+4)
  | 1 => store s p s.regs.rdi 4
  | 2 => store s (p+8) s.regs.rsi 5
  | 3 => callEffect 13038 s
  | 4 => load s .rdx p 4
  | 5 => load s .rcx (p+8) 5
  | 6 => load s .r8 s.regs.rdx 3
  | 7 =>
    let v := s.regs.r8 &&& 0xfffffffffffffffd
    ((s.undefBit.2.setFlags (Flags.logic .q v s.undefBit.1 s.flags)).setReg .q .r8 v).setRip (s.rip+4)
  | 8 => store s s.regs.rdx s.regs.r8 3
  | 9 => load s .r8 (s.regs.rcx+288) 7
  | 10 => ((s.setFlags (Flags.sub .q s.regs.r8 1 s.flags)).setReg .q .r8 (s.regs.r8-1)).setRip (s.rip+4)
  | 11 => store s (s.regs.rcx+288) s.regs.r8 7
  | 12 => plus s .rsp p 24 4
  | _ => (s.setReg .q .rsp (p + 8)).setRip (s.mem.readSize .q p)

@[simp] theorem fin0 : (0 : Fin 14).val = 0 := rfl
@[simp] theorem fin1 : (1 : Fin 14).val = 1 := rfl
@[simp] theorem fin2 : (2 : Fin 14).val = 2 := rfl
@[simp] theorem fin3 : (3 : Fin 14).val = 3 := rfl
@[simp] theorem fin4 : (4 : Fin 14).val = 4 := rfl
@[simp] theorem fin5 : (5 : Fin 14).val = 5 := rfl
@[simp] theorem fin6 : (6 : Fin 14).val = 6 := rfl
@[simp] theorem fin7 : (7 : Fin 14).val = 7 := rfl
@[simp] theorem fin8 : (8 : Fin 14).val = 8 := rfl
@[simp] theorem fin9 : (9 : Fin 14).val = 9 := rfl
@[simp] theorem fin10 : (10 : Fin 14).val = 10 := rfl
@[simp] theorem fin11 : (11 : Fin 14).val = 11 := rfl
@[simp] theorem fin12 : (12 : Fin 14).val = 12 := rfl
@[simp] theorem fin13 : (13 : Fin 14).val = 13 := rfl

theorem wordMask (v : Val) : v &&& 0xffffffffffffffff#64 = v := BitVec.and_allOnes

macro "check_mesh_remove_step" : tactic =>
  `(tactic| simp [step, Cpu.stopped, *, Op.lockIllegal, Operand.locked,
      show imulrEncodable .q = true by decide, wellFormed2, Operand.isMem, Cpu.readOperand,
      Cpu.writeOperand, Cpu.getReg, Cpu.readMem, Ea.addr, Ea.offset, Regs.get,
      effect,plus, VarintPut.X86_64.write_byte, callEffect, Cpu.push, load, store, Flags.shiftCount, Flags.addResult, Flags.subResult,
      BitVec.zero_sub, BitVec.and_self, Value.sar, Value.trunc, Size.mask, BitVec.and_allOnes, wordMask,
      Value.signExt, BitVec.signExtend_eq, Cpu.writeMem, Scale.toVal, Flags.inc, Flags.dec,
      ShellSize.X86_64.imul_low, ShellSize.X86_64.multiplied, BitVec.add_assoc])

end Libp2p.MeshRemove.X86_64
