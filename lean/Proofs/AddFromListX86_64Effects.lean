import Proofs.MsPutX86_64Steps
import Proofs.OnStreamCloseX86_64Steps
import Proofs.VarintPutX86_64
import Models.AddFromListX86_64
import Proofs.ShellSizeX86_64Steps
import Proofs.ShellAddressX86_64Steps

namespace Libp2p.AddFromList.X86_64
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

def regular (i : Fin 26) (s : Cpu) : Cpu :=
  let p := s.regs.rsp
  match i.val with
  | 0 => ((s.setFlags (Flags.sub .q p 104 s.flags)).setReg .q .rsp (p-104)).setRip (s.rip+4)
  | 1 => store s p s.regs.rdi 4
  | 2 => store s (p+8) s.regs.rsi 5
  | 3 => load s .r8 (s.regs.rsi+8) 4
  | 4 => (s.undefBit.2.setFlags (Flags.logic .q s.regs.r8 s.undefBit.1 s.flags)).setRip (s.rip+3)
  | 5 => branch s .e 73
  | 6 => (s.setReg .d .rax (s.mem.readSize .d s.regs.rdx)).setRip (s.rip+2)
  | 7 => plus s .rdx s.regs.rdx 4 4
  | 8 => ((s.setFlags (Flags.sub .q s.regs.r8 1 s.flags)).setReg .q .r8 (s.regs.r8-1)).setRip (s.rip+4)
  | 9 => store s (p+16) s.regs.rdx 5
  | 10 => store s (p+24) s.regs.r8 5
  | 11 => store s (p+40) s.regs.rax 5
  | 12 => load s .rcx s.regs.rsi 3
  | 13 => store s (p+48) s.regs.rcx 5
  | 14 => load s .rcx (s.regs.rsi+16) 4
  | 15 => store s (p+56) s.regs.rcx 5
  | 16 => load s .rdi p 4
  | 17 => (s.setReg .q .rsi (p+40)).setRip (s.rip+5)
  | 18 => callEffect (-30126) s
  | 19 => load s .rdx (p+16) 5
  | 20 => load s .r8 (p+24) 5
  | 21 => load s .rsi (p+8) 5
  | 22 => s.setRipChecked (s.rip+2+(-78))
  | 23 => zero s .rax 2
  | 24 => plus s .rsp p 104 4
  | _ => (s.setReg .q .rsp (p + 8)).setRip (s.mem.readSize .q p)

@[simp] theorem fin25 : (25 : Fin 26).val = 25 := rfl
@[simp] theorem fin0 : (0 : Fin 26).val = 0 := rfl
@[simp] theorem fin1 : (1 : Fin 26).val = 1 := rfl
@[simp] theorem fin2 : (2 : Fin 26).val = 2 := rfl
@[simp] theorem fin3 : (3 : Fin 26).val = 3 := rfl
@[simp] theorem fin4 : (4 : Fin 26).val = 4 := rfl
@[simp] theorem fin5 : (5 : Fin 26).val = 5 := rfl
@[simp] theorem fin6 : (6 : Fin 26).val = 6 := rfl
@[simp] theorem fin7 : (7 : Fin 26).val = 7 := rfl
@[simp] theorem fin8 : (8 : Fin 26).val = 8 := rfl
@[simp] theorem fin9 : (9 : Fin 26).val = 9 := rfl
@[simp] theorem fin10 : (10 : Fin 26).val = 10 := rfl
@[simp] theorem fin11 : (11 : Fin 26).val = 11 := rfl
@[simp] theorem fin12 : (12 : Fin 26).val = 12 := rfl
@[simp] theorem fin13 : (13 : Fin 26).val = 13 := rfl
@[simp] theorem fin14 : (14 : Fin 26).val = 14 := rfl
@[simp] theorem fin15 : (15 : Fin 26).val = 15 := rfl
@[simp] theorem fin16 : (16 : Fin 26).val = 16 := rfl
@[simp] theorem fin17 : (17 : Fin 26).val = 17 := rfl
@[simp] theorem fin18 : (18 : Fin 26).val = 18 := rfl
@[simp] theorem fin19 : (19 : Fin 26).val = 19 := rfl
@[simp] theorem fin20 : (20 : Fin 26).val = 20 := rfl
@[simp] theorem fin21 : (21 : Fin 26).val = 21 := rfl
@[simp] theorem fin22 : (22 : Fin 26).val = 22 := rfl
@[simp] theorem fin23 : (23 : Fin 26).val = 23 := rfl

@[simp] theorem fin24 : (24 : Fin 26).val = 24 := rfl

def jump78 (s : Cpu) := s.setRipChecked (s.rip+2+(-78))
def effect (i : Fin 26) (s : Cpu) := if i.val = 22 then jump78 s else regular i s

theorem wordMask (v : Val) : v &&& 0xffffffffffffffff#64 = v := BitVec.and_allOnes

macro "check_add_from_list_step" : tactic =>
  `(tactic| simp [step, Cpu.stopped, *, Op.lockIllegal, Operand.locked,
      show imulrEncodable .q = true by decide, wellFormed2, Operand.isMem, Cpu.readOperand,
      Cpu.writeOperand, Cpu.getReg, Cpu.readMem, Ea.addr, Ea.offset, Regs.get,
      effect,regular, shiftRight, shiftLeft, cmp, zero, plus, VarintPut.X86_64.write_byte, branch, callEffect, Cpu.push, load, store, Flags.shiftCount, Flags.addResult, Flags.subResult,
      BitVec.zero_sub, BitVec.and_self, Value.sar, Value.trunc, Size.mask, BitVec.and_allOnes, wordMask,
      Value.signExt, BitVec.signExtend_eq, Cpu.writeMem, Scale.toVal, Flags.inc, Flags.dec,
      ShellSize.X86_64.imul_low, ShellSize.X86_64.multiplied, BitVec.add_assoc])

end Libp2p.AddFromList.X86_64
