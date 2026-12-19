import Proofs.MsPutX86_64Steps
import Proofs.OnStreamCloseX86_64Steps
import Proofs.VarintPutX86_64
import Models.OnDialFailedX86_64
import Proofs.ShellSizeX86_64Steps
import Proofs.ShellAddressX86_64Steps

set_option maxRecDepth 100000
set_option maxHeartbeats 220000000
namespace Libp2p.OnDialFailed.X86_64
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

def zero (s : Cpu) (reg : GPR) (len : Nat) : Cpu :=
  let (af, next) := s.undefBit
  ((next.setFlags (Flags.logic .d 0 af s.flags)).setReg .d reg 0).setRip (s.rip + BitVec.ofNat 64 len)

def shiftRight (s : Cpu) (reg : GPR) (a : Val) (n size : Nat) : Cpu :=
  let result := a >>> n
  let next := if n = 0 then s else
    let (cf, x) := s.undefBit
    let (of, y) := x.undefBit
    let (af, z) := y.undefBit
    z.setFlags (Flags.shiftFlags .shr .q a result n cf of af z.flags)
  (next.setReg .q reg result).setRip (s.rip + BitVec.ofNat 64 size)

def shiftLeft (s : Cpu) (reg : GPR) (a : Val) (n size : Nat) : Cpu :=
  let result := a <<< n
  let next := if n = 0 then s else
    let (cf, x) := s.undefBit
    let (of, y) := x.undefBit
    let (af, z) := y.undefBit
    z.setFlags (Flags.shiftFlags .shl .q a result n cf of af z.flags)
  (next.setReg .q reg result).setRip (s.rip + BitVec.ofNat 64 size)

def effect (i : Fin 33) (s : Cpu) : Cpu :=
  let p := s.regs.rsp
  match i.val with
  | 0 => ((s.setFlags (Flags.sub .q s.regs.rsp 72 s.flags)).setReg .q .rsp (s.regs.rsp-72)).setRip (s.rip+4)
  | 1 => store s (s.regs.rsp+16) s.regs.rdi 5
  | 2 => store s (s.regs.rsp+24) s.regs.rdx 5
  | 3 => store s (s.regs.rsp+32) s.regs.rcx 5
  | 4 => (s.setReg .q .rdx (s.regs.rsp+48)).setRip (s.rip+5)
  | 5 => callEffect (-27309) s
  | 6 => load s .r8 (s.regs.rsp+48) 5
  | 7 => (s.setFlags (Flags.sub .q s.regs.r8 0 s.flags)).setRip (s.rip+4)
  | 8 => if Cc.e.eval s.flags then s.setRip (s.rip + 2 + 91) else s.setRip (s.rip+2)
  | 9 => load s .rdi (s.regs.rsp+16) 5
  | 10 => plus s .r8 s.regs.r8 s.regs.rdi 3
  | 11 => load s .r10 (s.regs.r8+8) 4
  | 12 =>
    let v := s.regs.r10 &&& 1024
    let next := s.undefBit.2.setFlags (Flags.logic .q v s.undefBit.1 s.flags)
    (next.setReg .q .r10 v).setRip (s.rip+7)
  | 13 => (s.setFlags (Flags.sub .q s.regs.r10 0 s.flags)).setRip (s.rip+4)
  | 14 => if Cc.ne.eval s.flags then s.setRip (s.rip + 2 + 66) else s.setRip (s.rip+2)
  | 15 => load s .r9 s.regs.r8 3
  | 16 => shiftRight s .r9 s.regs.r9 32 4
  | 17 => (s.setFlags (Flags.sub .q s.regs.r9 7 s.flags)).setRip (s.rip+4)
  | 18 => if Cc.e.eval s.flags then s.setRip (s.rip + 2 + 38) else s.setRip (s.rip+2)
  | 19 => (s.setFlags (Flags.sub .q s.regs.r9 1 s.flags)).setRip (s.rip+4)
  | 20 => if Cc.ne.eval s.flags then s.setRip (s.rip + 2 + 47) else s.setRip (s.rip+2)
  | 21 => (s.setReg .q .r8 1).setRip (s.rip+7)
  | 22 => store s (s.regs.rsp+40) s.regs.r8 5
  | 23 => (s.setReg .q .rsi (s.regs.rsp+40)).setRip (s.rip+5)
  | 24 => load s .rdx (s.regs.rsp+24) 5
  | 25 => load s .rcx (s.regs.rsp+32) 5
  | 26 => callEffect 85564 s
  | 27 => load s .rdi (s.regs.rsp+16) 5
  | 28 => (s.setReg .q .rsi (s.regs.rsp+48)).setRip (s.rip+5)
  | 29 => callEffect (-2195) s
  | 30 => (s.setReg .q .rax 0).setRip (s.rip+7)
  | 31 => plus s .rsp s.regs.rsp 72 4
  | _ => (s.setReg .q .rsp (p + 8)).setRip (s.mem.readSize .q p)

@[simp] theorem fin0 : (0 : Fin 33).val = 0 := rfl
@[simp] theorem fin1 : (1 : Fin 33).val = 1 := rfl
@[simp] theorem fin2 : (2 : Fin 33).val = 2 := rfl
@[simp] theorem fin3 : (3 : Fin 33).val = 3 := rfl
@[simp] theorem fin4 : (4 : Fin 33).val = 4 := rfl
@[simp] theorem fin5 : (5 : Fin 33).val = 5 := rfl
@[simp] theorem fin6 : (6 : Fin 33).val = 6 := rfl
@[simp] theorem fin7 : (7 : Fin 33).val = 7 := rfl
@[simp] theorem fin8 : (8 : Fin 33).val = 8 := rfl
@[simp] theorem fin9 : (9 : Fin 33).val = 9 := rfl
@[simp] theorem fin10 : (10 : Fin 33).val = 10 := rfl
@[simp] theorem fin11 : (11 : Fin 33).val = 11 := rfl
@[simp] theorem fin12 : (12 : Fin 33).val = 12 := rfl
@[simp] theorem fin13 : (13 : Fin 33).val = 13 := rfl
@[simp] theorem fin14 : (14 : Fin 33).val = 14 := rfl
@[simp] theorem fin15 : (15 : Fin 33).val = 15 := rfl
@[simp] theorem fin16 : (16 : Fin 33).val = 16 := rfl
@[simp] theorem fin17 : (17 : Fin 33).val = 17 := rfl
@[simp] theorem fin18 : (18 : Fin 33).val = 18 := rfl
@[simp] theorem fin19 : (19 : Fin 33).val = 19 := rfl
@[simp] theorem fin20 : (20 : Fin 33).val = 20 := rfl
@[simp] theorem fin21 : (21 : Fin 33).val = 21 := rfl
@[simp] theorem fin22 : (22 : Fin 33).val = 22 := rfl
@[simp] theorem fin23 : (23 : Fin 33).val = 23 := rfl
@[simp] theorem fin24 : (24 : Fin 33).val = 24 := rfl
@[simp] theorem fin25 : (25 : Fin 33).val = 25 := rfl
@[simp] theorem fin26 : (26 : Fin 33).val = 26 := rfl
@[simp] theorem fin27 : (27 : Fin 33).val = 27 := rfl
@[simp] theorem fin28 : (28 : Fin 33).val = 28 := rfl
@[simp] theorem fin29 : (29 : Fin 33).val = 29 := rfl
@[simp] theorem fin30 : (30 : Fin 33).val = 30 := rfl
@[simp] theorem fin31 : (31 : Fin 33).val = 31 := rfl
@[simp] theorem fin32 : (32 : Fin 33).val = 32 := rfl

theorem wordMask (v : Val) : v &&& 0xffffffffffffffff#64 = v := BitVec.and_allOnes

macro "check_on_dial_failed_step" : tactic =>
  `(tactic| simp [step, Cpu.stopped, *, Op.lockIllegal, Operand.locked,
      show imulrEncodable .q = true by decide, wellFormed2, Operand.isMem, Cpu.readOperand,
      Cpu.writeOperand, Cpu.getReg, Cpu.readMem, Ea.addr, Ea.offset, Regs.get,
      effect,plus,zero,shiftRight,shiftLeft, VarintPut.X86_64.write_byte, callEffect, Cpu.push, load, store, Flags.shiftCount, Flags.addResult, Flags.subResult,
      BitVec.zero_sub, BitVec.and_self, Value.sar, Value.trunc, Size.mask, BitVec.and_allOnes, wordMask,
      Value.signExt, BitVec.signExtend_eq, Cpu.writeMem, Scale.toVal, Flags.inc, Flags.dec,
      ShellSize.X86_64.imul_low, ShellSize.X86_64.multiplied, BitVec.add_assoc])

end Libp2p.OnDialFailed.X86_64
