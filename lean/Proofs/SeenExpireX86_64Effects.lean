import Proofs.MsPutX86_64Steps
import Proofs.OnStreamCloseX86_64Steps
import Proofs.VarintPutX86_64
import Models.SeenExpireX86_64
import Proofs.ShellSizeX86_64Steps
import Proofs.ShellAddressX86_64Steps

namespace Libp2p.SeenExpire.X86_64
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

def regular (i : Fin 33) (s : Cpu) : Cpu :=
  let p := s.regs.rsp
  match i.val with
  | 0 => ((s.setFlags (Flags.sub .q s.regs.rsp 40 s.flags)).setReg .q .rsp (s.regs.rsp-40)).setRip (s.rip+4)
  | 1 => store s p s.regs.rdi 4
  | 2 => store s (p+8) s.regs.rsi 5
  | 3 => store s (p+16) s.regs.rdx 5
  | 4 => store s (p+24) s.regs.rcx 5
  | 5 => load s .rdi p 4
  | 6 => load s .rsi (p+8) 5
  | 7 => load s .rdx (p+16) 5
  | 8 => load s .rcx (p+24) 5
  | 9 => load s .rax s.regs.rcx 3
  | 10 => (s.undefBit.2.setFlags (Flags.logic .q s.regs.rax s.undefBit.1 s.flags)).setRip (s.rip+3)
  | 11 => branch s .e 62
  | 12 => load s .r8 (s.regs.rsi+24) 4
  | 13 => load s .r9 (s.regs.rsi+32) 4
  | 14 => ((s.setFlags (Flags.sub .q s.regs.r8 s.regs.rax s.flags)).setReg .q .r8 (s.regs.r8-s.regs.rax)).setRip (s.rip+3)
  | 15 => (s.setReg .q .rax s.regs.r8).setRip (s.rip+3)
  | 16 => shiftRight s .rax s.regs.rax 63 4
  | 17 => ((s.undefBit.2.setFlags (Flags.logic .q (s.regs.rax &&& s.regs.r9) s.undefBit.1 s.flags)).setReg .q .rax (s.regs.rax &&& s.regs.r9)).setRip (s.rip+3)
  | 18 => plus s .r8 s.regs.r8 s.regs.rax 3
  | 19 => ShellSize.X86_64.multiplied s .rax s.regs.r8 96 4
  | 20 => plus s .rax s.regs.rax s.regs.rdx 3
  | 21 => load s .rax (s.regs.rax+40) 4
  | 22 => load s .r9 (s.regs.rsi+48) 4
  | 23 => plus s .rax s.regs.rax s.regs.r9 3
  | 24 => load s .r9 (s.regs.rsi+40) 4
  | 25 => cmp s .q s.regs.rax s.regs.r9 3
  | 26 => branch s .a 11
  | 27 => store s (s.regs.rsi+8) s.regs.r8 4
  | 28 => callEffect 48562 s
  | 29 => s.setRipChecked (s.rip+2+(-89))
  | 30 => zero s .rax 2
  | 31 => plus s .rsp s.regs.rsp 40 4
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

def jump89 (s : Cpu) := s.setRipChecked (s.rip+2+(-89))

def effect (i : Fin 33) (s : Cpu) := if i.val = 29 then jump89 s else regular i s

theorem wordMask (v : Val) : v &&& 0xffffffffffffffff#64 = v := BitVec.and_allOnes

macro "check_seen_expire_step" : tactic =>
  `(tactic| simp [step, Cpu.stopped, *, Op.lockIllegal, Operand.locked,
      show imulrEncodable .q = true by decide, wellFormed2, Operand.isMem, Cpu.readOperand,
      Cpu.writeOperand, Cpu.getReg, Cpu.readMem, Ea.addr, Ea.offset, Regs.get,
      effect,regular, shiftRight, shiftLeft, cmp, zero, plus, VarintPut.X86_64.write_byte, branch, callEffect, Cpu.push, load, store, Flags.shiftCount, Flags.addResult, Flags.subResult,
      BitVec.zero_sub, BitVec.and_self, Value.sar, Value.trunc, Size.mask, BitVec.and_allOnes, wordMask,
      Value.signExt, BitVec.signExtend_eq, Cpu.writeMem, Scale.toVal, Flags.inc, Flags.dec,
      ShellSize.X86_64.imul_low, ShellSize.X86_64.multiplied, BitVec.add_assoc])

end Libp2p.SeenExpire.X86_64
