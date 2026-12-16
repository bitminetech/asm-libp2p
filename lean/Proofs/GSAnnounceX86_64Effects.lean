import Proofs.MsPutX86_64Steps
import Proofs.OnStreamCloseX86_64Steps
import Proofs.VarintPutX86_64
import Models.GSAnnounceX86_64
import Proofs.ShellSizeX86_64Steps
import Proofs.ShellAddressX86_64Steps

namespace Libp2p.GSAnnounce.X86_64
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

def regular (i : Fin 37) (s : Cpu) : Cpu :=
  let p := s.regs.rsp
  match i.val with
  | 0 => ((s.setFlags (Flags.sub .q p 120 s.flags)).setReg .q .rsp (p-120)).setRip (s.rip+4)
  | 1 => store s p s.regs.rdi 4
  | 2 => store s (p+8) s.regs.rsi 5
  | 3 => load s .r8 (s.regs.rsi+8) 4
  | 4 => load s .rdx s.regs.rsi 3
  | 5 => (s.undefBit.2.setFlags (Flags.logic .q s.regs.r8 s.undefBit.1 s.flags)).setRip (s.rip+3)
  | 6 => branch s .e 120
  | 7 => store s (p+80) s.regs.rdx 5
  | 8 => load s .rdi p 4
  | 9 => plus s .rdi s.regs.rdi s.regs.rdx 3
  | 10 => plus s .rdx s.regs.rdx 184 7
  | 11 => ((s.setFlags (Flags.sub .q s.regs.r8 1 s.flags)).setReg .q .r8 (s.regs.r8-1)).setRip (s.rip+4)
  | 12 => store s (p+16) s.regs.rdx 5
  | 13 => store s (p+24) s.regs.r8 5
  | 14 => load s .rcx (s.regs.rsi+16) 4
  | 15 => store s (p+88) s.regs.rcx 5
  | 16 => load s .rcx (s.regs.rsi+24) 4
  | 17 => store s (p+96) s.regs.rcx 5
  | 18 => load s .rcx (s.regs.rsi+32) 4
  | 19 => store s (p+104) s.regs.rcx 5
  | 20 => load s .rcx (s.regs.rsi+40) 4
  | 21 => store s (p+112) s.regs.rcx 5
  | 22 => (s.setReg .q .rsi (p+40)).setRip (s.rip+5)
  | 23 => callEffect (-8904) s
  | 24 => load s .rcx (p+40) 5
  | 25 => (s.undefBit.2.setFlags (Flags.logic .q s.regs.rcx s.undefBit.1 s.flags)).setRip (s.rip+3)
  | 26 => branch s .e 14
  | 27 => load s .rdi p 4
  | 28 => (s.setReg .q .rsi (p+40)).setRip (s.rip+5)
  | 29 => callEffect (-4240) s
  | 30 => load s .rdx (p+16) 5
  | 31 => load s .r8 (p+24) 5
  | 32 => load s .rsi (p+8) 5
  | 33 => s.setRipChecked (s.rip+2+(-125))
  | 34 => zero s .rax 2
  | 35 => plus s .rsp p 120 4
  | _ => (s.setReg .q .rsp (p + 8)).setRip (s.mem.readSize .q p)

@[simp] theorem fin26 : (26 : Fin 37).val = 26 := rfl
@[simp] theorem fin27 : (27 : Fin 37).val = 27 := rfl
@[simp] theorem fin28 : (28 : Fin 37).val = 28 := rfl
@[simp] theorem fin29 : (29 : Fin 37).val = 29 := rfl
@[simp] theorem fin30 : (30 : Fin 37).val = 30 := rfl
@[simp] theorem fin31 : (31 : Fin 37).val = 31 := rfl
@[simp] theorem fin32 : (32 : Fin 37).val = 32 := rfl
@[simp] theorem fin33 : (33 : Fin 37).val = 33 := rfl
@[simp] theorem fin34 : (34 : Fin 37).val = 34 := rfl
@[simp] theorem fin35 : (35 : Fin 37).val = 35 := rfl
@[simp] theorem fin36 : (36 : Fin 37).val = 36 := rfl
@[simp] theorem fin25 : (25 : Fin 37).val = 25 := rfl
@[simp] theorem fin0 : (0 : Fin 37).val = 0 := rfl
@[simp] theorem fin1 : (1 : Fin 37).val = 1 := rfl
@[simp] theorem fin2 : (2 : Fin 37).val = 2 := rfl
@[simp] theorem fin3 : (3 : Fin 37).val = 3 := rfl
@[simp] theorem fin4 : (4 : Fin 37).val = 4 := rfl
@[simp] theorem fin5 : (5 : Fin 37).val = 5 := rfl
@[simp] theorem fin6 : (6 : Fin 37).val = 6 := rfl
@[simp] theorem fin7 : (7 : Fin 37).val = 7 := rfl
@[simp] theorem fin8 : (8 : Fin 37).val = 8 := rfl
@[simp] theorem fin9 : (9 : Fin 37).val = 9 := rfl
@[simp] theorem fin10 : (10 : Fin 37).val = 10 := rfl
@[simp] theorem fin11 : (11 : Fin 37).val = 11 := rfl
@[simp] theorem fin12 : (12 : Fin 37).val = 12 := rfl
@[simp] theorem fin13 : (13 : Fin 37).val = 13 := rfl
@[simp] theorem fin14 : (14 : Fin 37).val = 14 := rfl
@[simp] theorem fin15 : (15 : Fin 37).val = 15 := rfl
@[simp] theorem fin16 : (16 : Fin 37).val = 16 := rfl
@[simp] theorem fin17 : (17 : Fin 37).val = 17 := rfl
@[simp] theorem fin18 : (18 : Fin 37).val = 18 := rfl
@[simp] theorem fin19 : (19 : Fin 37).val = 19 := rfl
@[simp] theorem fin20 : (20 : Fin 37).val = 20 := rfl
@[simp] theorem fin21 : (21 : Fin 37).val = 21 := rfl
@[simp] theorem fin22 : (22 : Fin 37).val = 22 := rfl
@[simp] theorem fin23 : (23 : Fin 37).val = 23 := rfl

@[simp] theorem fin24 : (24 : Fin 37).val = 24 := rfl

def jump125 (s : Cpu) := s.setRipChecked (s.rip+2+(-125))
def effect (i : Fin 37) (s : Cpu) := if i.val = 33 then jump125 s else regular i s

theorem wordMask (v : Val) : v &&& 0xffffffffffffffff#64 = v := BitVec.and_allOnes

macro "check_gs_announce_step" : tactic =>
  `(tactic| simp [step, Cpu.stopped, *, Op.lockIllegal, Operand.locked,
      show imulrEncodable .q = true by decide, wellFormed2, Operand.isMem, Cpu.readOperand,
      Cpu.writeOperand, Cpu.getReg, Cpu.readMem, Ea.addr, Ea.offset, Regs.get,
      effect,regular, shiftRight, shiftLeft, cmp, zero, plus, VarintPut.X86_64.write_byte, branch, callEffect, Cpu.push, load, store, Flags.shiftCount, Flags.addResult, Flags.subResult,
      BitVec.zero_sub, BitVec.and_self, Value.sar, Value.trunc, Size.mask, BitVec.and_allOnes, wordMask,
      Value.signExt, BitVec.signExtend_eq, Cpu.writeMem, Scale.toVal, Flags.inc, Flags.dec,
      ShellSize.X86_64.imul_low, ShellSize.X86_64.multiplied, BitVec.add_assoc])

end Libp2p.GSAnnounce.X86_64
