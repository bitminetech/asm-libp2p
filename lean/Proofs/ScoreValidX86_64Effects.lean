import Proofs.MsPutX86_64Steps
import Proofs.OnStreamCloseX86_64Steps
import Proofs.VarintPutX86_64
import Models.ScoreValidX86_64
import Proofs.ShellSizeX86_64Steps
import Proofs.ShellAddressX86_64Steps

namespace Libp2p.ScoreValid.X86_64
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

def branch (s : Cpu) (cc : Cc) (delta : Val) : Cpu :=
  if cc.eval s.flags then s.setRipChecked (s.rip + 2#64 + delta) else s.setRip (s.rip + 2#64)

def zero (s : Cpu) (reg : GPR) (len : Nat) : Cpu :=
  let (af, next) := s.undefBit
  ((next.setFlags (Flags.logic .d 0 af s.flags)).setReg .d reg 0).setRip (s.rip + BitVec.ofNat 64 len)

def shiftRight (s : Cpu) (reg : GPR) (a : Val) (n size : Nat) : Cpu :=
  let result := a.sshiftRight n
  let next := if n = 0 then s else
    let (cf, x) := s.undefBit
    let (of, y) := x.undefBit
    let (af, z) := y.undefBit
    z.setFlags (Flags.shiftFlags .sar .q a result n cf of af z.flags)
  (next.setReg .q reg result).setRip (s.rip + BitVec.ofNat 64 size)

def shiftLeft (s : Cpu) (reg : GPR) (a : Val) (n size : Nat) : Cpu :=
  let result := a <<< n
  let next := if n = 0 then s else
    let (cf, x) := s.undefBit
    let (of, y) := x.undefBit
    let (af, z) := y.undefBit
    z.setFlags (Flags.shiftFlags .shl .q a result n cf of af z.flags)
  (next.setReg .q reg result).setRip (s.rip + BitVec.ofNat 64 size)

def cmp (s : Cpu) (size : Size) (left right : Val) (len : Nat) : Cpu :=
  (s.setFlags (Flags.sub size left right s.flags)).setRip (s.rip + BitVec.ofNat 64 len)

def plus (s : Cpu) (d : GPR) (a v n : Word) :=
  ((s.setFlags (Flags.add .q a v s.flags)).setReg .q d (a+v)).setRip (s.rip+n)

def regular (i : Fin 25) (s : Cpu) : Cpu :=
  let p := s.regs.rsp
  match i.val with
  | 0 => ((s.setFlags (Flags.sub .q s.regs.rsp 56 s.flags)).setReg .q .rsp (s.regs.rsp-56)).setRip (s.rip+4)
  | 1 => store s p s.regs.rdi 4
  | 2 => load s .rcx s.regs.rsi 3
  | 3 => load s .rdx (s.regs.rsi+8) 4
  | 4 => (s.setReg .q .rsi (s.regs.rsi+22)).setRip (s.rip+4)
  | 5 => store s (p+32) s.regs.rcx 5
  | 6 => store s (p+40) 1 9
  | 7 => (s.undefBit.2.setFlags (Flags.logic .q s.regs.rdx s.undefBit.1 s.flags)).setRip (s.rip+3)
  | 8 => branch s .e 61
  | 9 => (s.setReg .d .rax (Value.zext .w (s.mem.readSize .w s.regs.rsi))).setRip (s.rip+3)
  | 10 => plus s .rsi s.regs.rsi 2 4
  | 11 => ((s.setFlags (Flags.sub .q s.regs.rdx 1 s.flags)).setReg .q .rdx (s.regs.rdx-1)).setRip (s.rip+4)
  | 12 => store s (p+8) s.regs.rsi 5
  | 13 => store s (p+16) s.regs.rdx 5
  | 14 => store s (p+24) s.regs.rax 5
  | 15 => load s .rdi p 4
  | 16 => (s.setReg .q .rsi (p+24)).setRip (s.rip+5)
  | 17 => callEffect (-12254) s
  | 18 => load s .rsi (p+8) 5
  | 19 => load s .rdx (p+16) 5
  | 20 => store s (p+40) 0 9
  | 21 => s.setRipChecked (s.rip+2+(-66))
  | 22 => zero s .rax 2
  | 23 => plus s .rsp s.regs.rsp 56 4
  | _ => (s.setReg .q .rsp (p + 8)).setRip (s.mem.readSize .q p)

@[simp] theorem fin0 : (0 : Fin 25).val = 0 := rfl
@[simp] theorem fin1 : (1 : Fin 25).val = 1 := rfl
@[simp] theorem fin2 : (2 : Fin 25).val = 2 := rfl
@[simp] theorem fin3 : (3 : Fin 25).val = 3 := rfl
@[simp] theorem fin4 : (4 : Fin 25).val = 4 := rfl
@[simp] theorem fin5 : (5 : Fin 25).val = 5 := rfl
@[simp] theorem fin6 : (6 : Fin 25).val = 6 := rfl
@[simp] theorem fin7 : (7 : Fin 25).val = 7 := rfl
@[simp] theorem fin8 : (8 : Fin 25).val = 8 := rfl
@[simp] theorem fin9 : (9 : Fin 25).val = 9 := rfl
@[simp] theorem fin10 : (10 : Fin 25).val = 10 := rfl
@[simp] theorem fin11 : (11 : Fin 25).val = 11 := rfl
@[simp] theorem fin12 : (12 : Fin 25).val = 12 := rfl
@[simp] theorem fin13 : (13 : Fin 25).val = 13 := rfl
@[simp] theorem fin14 : (14 : Fin 25).val = 14 := rfl
@[simp] theorem fin15 : (15 : Fin 25).val = 15 := rfl
@[simp] theorem fin16 : (16 : Fin 25).val = 16 := rfl
@[simp] theorem fin17 : (17 : Fin 25).val = 17 := rfl
@[simp] theorem fin18 : (18 : Fin 25).val = 18 := rfl
@[simp] theorem fin19 : (19 : Fin 25).val = 19 := rfl
@[simp] theorem fin20 : (20 : Fin 25).val = 20 := rfl
@[simp] theorem fin21 : (21 : Fin 25).val = 21 := rfl
@[simp] theorem fin22 : (22 : Fin 25).val = 22 := rfl
@[simp] theorem fin23 : (23 : Fin 25).val = 23 := rfl

@[simp] theorem fin24 : (24 : Fin 25).val = 24 := rfl

def jump66 (s : Cpu) := s.setRipChecked (s.rip+2+(-66))
def effect (i : Fin 25) (s : Cpu) := if i.val = 21 then jump66 s else regular i s

theorem wordMask (v : Val) : v &&& 0xffffffffffffffff#64 = v := BitVec.and_allOnes

macro "check_score_valid_step" : tactic =>
  `(tactic| simp [step, Cpu.stopped, *, Op.lockIllegal, Operand.locked,
      show imulrEncodable .q = true by decide, wellFormed2, Operand.isMem, Cpu.readOperand,
      Cpu.writeOperand, Cpu.getReg, Cpu.readMem, Ea.addr, Ea.offset, Regs.get,
      effect,regular, shiftRight, shiftLeft, cmp, zero, plus, VarintPut.X86_64.write_byte, branch, callEffect, Cpu.push, load, store, Flags.shiftCount, Flags.addResult, Flags.subResult,
      BitVec.zero_sub, BitVec.and_self, Value.sar, Value.trunc, Size.mask, BitVec.and_allOnes, wordMask,
      Value.signExt, BitVec.signExtend_eq, Cpu.writeMem, Scale.toVal, Flags.inc, Flags.dec,
      ShellSize.X86_64.imul_low, ShellSize.X86_64.multiplied, BitVec.add_assoc])

end Libp2p.ScoreValid.X86_64
