import Proofs.MsPutX86_64Steps
import Proofs.OnStreamCloseX86_64Steps
import Proofs.VarintPutX86_64
import Models.GSSendPartialX86_64
import Proofs.ShellSizeX86_64Steps
import Proofs.ShellAddressX86_64Steps

namespace Libp2p.GSSendPartial.X86_64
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

def cmp (s : Cpu) (size : Size) (left right : Val) (len : Nat) : Cpu :=
  (s.setFlags (Flags.sub size left right s.flags)).setRip (s.rip + BitVec.ofNat 64 len)

def plus (s : Cpu) (d : GPR) (a v n : Word) :=
  ((s.setFlags (Flags.add .q a v s.flags)).setReg .q d (a+v)).setRip (s.rip+n)

def jump39 (s : Cpu) := s.setRipChecked (s.rip+2+(-39))
def jump30 (s : Cpu) := s.setRipChecked (s.rip+2+(-30))
def jump26 (s : Cpu) := s.setRipChecked (s.rip+2+(-26))
def jump98 (s : Cpu) := s.setRipChecked (s.rip+2+(-98))

def regular (i : Fin 66) (s : Cpu) : Cpu :=
  let p := s.regs.rsp
  match i.val with
  | 0 => ((s.setFlags (Flags.sub .q s.regs.rsp 24 s.flags)).setReg .q .rsp (s.regs.rsp-24)).setRip (s.rip+4)
  | 1 => store s s.regs.rsp s.regs.rdi 4
  | 2 => store s (s.regs.rsp+8) s.regs.rsi 5
  | 3 => store s (s.regs.rsp+16) s.regs.rdx 5
  | 4 => (s.setReg .d .rcx 0).setRip (s.rip+5)
  | 5 => load s .rdx (s.regs.rsi+48) 4
  | 6 => (s.undefBit.2.setFlags (Flags.logic .q s.regs.rdx s.undefBit.1 s.flags)).setRip (s.rip+3)
  | 7 => branch s .e (30)
  | 8 => load s .rdx (s.regs.rsi+56) 4
  | 9 => plus s .rcx s.regs.rcx s.regs.rdx 3
  | 10 => plus s .rcx s.regs.rcx 1 4
  | 11 => plus s .rcx s.regs.rcx 1 4
  | 12 => shiftRight s .rdx s.regs.rdx 7 4
  | 13 => (s.undefBit.2.setFlags (Flags.logic .q s.regs.rdx s.undefBit.1 s.flags)).setRip (s.rip+3)
  | 14 => branch s .ne (-13)
  | 15 => plus s .rsi s.regs.rsi 24 4
  | 16 => s.setRipChecked (s.rip+2+(-39))
  | 17 => load s .rsi (s.regs.rsp+8) 5
  | 18 => store s (s.regs.rsi+16) s.regs.rcx 4
  | 19 => (s.setReg .d .rdx 10).setRip (s.rip+5)
  | 20 => store s (s.regs.rsi+24) s.regs.rdx 4
  | 21 => callEffect 8811 s
  | 22 => load s .rsi (s.regs.rsp+8) 5
  | 23 => load s .rdx (s.regs.rsi+8) 4
  | 24 => (s.undefBit.2.setFlags (Flags.logic .q s.regs.rdx s.undefBit.1 s.flags)).setRip (s.rip+3)
  | 25 => if Cc.e.eval s.flags then s.setRipChecked (s.rip+6+132) else s.setRip (s.rip+6)
  | 26 => load s .rdi s.regs.rsp 4
  | 27 => plus s .rdx s.regs.rdx s.regs.rdi 3
  | 28 => load s .rdi (s.regs.rsp+16) 5
  | 29 => load s .rcx (s.regs.rsi+48) 4
  | 30 => (s.undefBit.2.setFlags (Flags.logic .q s.regs.rcx s.undefBit.1 s.flags)).setRip (s.rip+3)
  | 31 => branch s .e (89)
  | 32 => ({s with mem := s.mem.write s.regs.rdx (s.regs.rcx.truncate 8)} : Cpu).setRip (s.rip+2)
  | 33 => plus s .rdx s.regs.rdx 1 4
  | 34 => load s .rcx (s.regs.rsi+56) 4
  | 35 => cmp s .q s.regs.rcx 128 7
  | 36 => branch s .b (21)
  | 37 => (s.setReg .q .rax s.regs.rcx).setRip (s.rip+3)
  | 38 => ((s.undefBit.2.setFlags (Flags.logic .q (s.regs.rax ||| 128) s.undefBit.1 s.flags)).setReg .q .rax (s.regs.rax ||| 128)).setRip (s.rip+6)
  | 39 => ({s with mem := s.mem.write s.regs.rdx (s.regs.rax.truncate 8)} : Cpu).setRip (s.rip+2)
  | 40 => plus s .rdx s.regs.rdx 1 4
  | 41 => shiftRight s .rcx s.regs.rcx 7 4
  | 42 => s.setRipChecked (s.rip+2+(-30))
  | 43 => ({s with mem := s.mem.write s.regs.rdx (s.regs.rcx.truncate 8)} : Cpu).setRip (s.rip+2)
  | 44 => plus s .rdx s.regs.rdx 1 4
  | 45 => load s .rcx (s.regs.rsi+64) 4
  | 46 => plus s .rcx s.regs.rcx s.regs.rdi 3
  | 47 => load s .rax (s.regs.rsi+56) 4
  | 48 => (s.undefBit.2.setFlags (Flags.logic .q s.regs.rax s.undefBit.1 s.flags)).setRip (s.rip+3)
  | 49 => branch s .e (21)
  | 50 => (s.setReg .d .r8 ((s.mem.read s.regs.rcx).setWidth 64)).setRip (s.rip+4)
  | 51 => ({s with mem := s.mem.write s.regs.rdx (s.regs.r8.truncate 8)} : Cpu).setRip (s.rip+3)
  | 52 => plus s .rcx s.regs.rcx 1 4
  | 53 => plus s .rdx s.regs.rdx 1 4
  | 54 => ((s.setFlags (Flags.sub .q s.regs.rax 1 s.flags)).setReg .q .rax (s.regs.rax-1)).setRip (s.rip+4)
  | 55 => s.setRipChecked (s.rip+2+(-26))
  | 56 => plus s .rsi s.regs.rsi 24 4
  | 57 => s.setRipChecked (s.rip+2+(-98))
  | 58 => load s .rdi s.regs.rsp 4
  | 59 => load s .rsi (s.regs.rsp+8) 5
  | 60 => load s .rcx (s.regs.rsi+40) 4
  | 61 => store s (s.regs.rsi+8) s.regs.rcx 4
  | 62 => callEffect (-48427) s
  | 63 => zero s .rax 2
  | 64 => plus s .rsp s.regs.rsp 24 4
  | _ => (s.setReg .q .rsp (p + 8)).setRip (s.mem.readSize .q p)

@[simp] theorem fin0 : (0 : Fin 66).val = 0 := rfl
@[simp] theorem fin1 : (1 : Fin 66).val = 1 := rfl
@[simp] theorem fin2 : (2 : Fin 66).val = 2 := rfl
@[simp] theorem fin3 : (3 : Fin 66).val = 3 := rfl
@[simp] theorem fin4 : (4 : Fin 66).val = 4 := rfl
@[simp] theorem fin5 : (5 : Fin 66).val = 5 := rfl
@[simp] theorem fin6 : (6 : Fin 66).val = 6 := rfl
@[simp] theorem fin7 : (7 : Fin 66).val = 7 := rfl
@[simp] theorem fin8 : (8 : Fin 66).val = 8 := rfl
@[simp] theorem fin9 : (9 : Fin 66).val = 9 := rfl
@[simp] theorem fin10 : (10 : Fin 66).val = 10 := rfl
@[simp] theorem fin11 : (11 : Fin 66).val = 11 := rfl
@[simp] theorem fin12 : (12 : Fin 66).val = 12 := rfl
@[simp] theorem fin13 : (13 : Fin 66).val = 13 := rfl
@[simp] theorem fin14 : (14 : Fin 66).val = 14 := rfl
@[simp] theorem fin15 : (15 : Fin 66).val = 15 := rfl
@[simp] theorem fin16 : (16 : Fin 66).val = 16 := rfl
@[simp] theorem fin17 : (17 : Fin 66).val = 17 := rfl
@[simp] theorem fin18 : (18 : Fin 66).val = 18 := rfl
@[simp] theorem fin19 : (19 : Fin 66).val = 19 := rfl
@[simp] theorem fin20 : (20 : Fin 66).val = 20 := rfl
@[simp] theorem fin21 : (21 : Fin 66).val = 21 := rfl
@[simp] theorem fin22 : (22 : Fin 66).val = 22 := rfl
@[simp] theorem fin23 : (23 : Fin 66).val = 23 := rfl
@[simp] theorem fin24 : (24 : Fin 66).val = 24 := rfl
@[simp] theorem fin25 : (25 : Fin 66).val = 25 := rfl
@[simp] theorem fin26 : (26 : Fin 66).val = 26 := rfl
@[simp] theorem fin27 : (27 : Fin 66).val = 27 := rfl
@[simp] theorem fin28 : (28 : Fin 66).val = 28 := rfl
@[simp] theorem fin29 : (29 : Fin 66).val = 29 := rfl
@[simp] theorem fin30 : (30 : Fin 66).val = 30 := rfl
@[simp] theorem fin31 : (31 : Fin 66).val = 31 := rfl
@[simp] theorem fin32 : (32 : Fin 66).val = 32 := rfl
@[simp] theorem fin33 : (33 : Fin 66).val = 33 := rfl
@[simp] theorem fin34 : (34 : Fin 66).val = 34 := rfl
@[simp] theorem fin35 : (35 : Fin 66).val = 35 := rfl
@[simp] theorem fin36 : (36 : Fin 66).val = 36 := rfl
@[simp] theorem fin37 : (37 : Fin 66).val = 37 := rfl
@[simp] theorem fin38 : (38 : Fin 66).val = 38 := rfl
@[simp] theorem fin39 : (39 : Fin 66).val = 39 := rfl
@[simp] theorem fin40 : (40 : Fin 66).val = 40 := rfl
@[simp] theorem fin41 : (41 : Fin 66).val = 41 := rfl
@[simp] theorem fin42 : (42 : Fin 66).val = 42 := rfl
@[simp] theorem fin43 : (43 : Fin 66).val = 43 := rfl
@[simp] theorem fin44 : (44 : Fin 66).val = 44 := rfl
@[simp] theorem fin45 : (45 : Fin 66).val = 45 := rfl
@[simp] theorem fin46 : (46 : Fin 66).val = 46 := rfl
@[simp] theorem fin47 : (47 : Fin 66).val = 47 := rfl
@[simp] theorem fin48 : (48 : Fin 66).val = 48 := rfl
@[simp] theorem fin49 : (49 : Fin 66).val = 49 := rfl
@[simp] theorem fin50 : (50 : Fin 66).val = 50 := rfl
@[simp] theorem fin51 : (51 : Fin 66).val = 51 := rfl
@[simp] theorem fin52 : (52 : Fin 66).val = 52 := rfl
@[simp] theorem fin53 : (53 : Fin 66).val = 53 := rfl
@[simp] theorem fin54 : (54 : Fin 66).val = 54 := rfl
@[simp] theorem fin55 : (55 : Fin 66).val = 55 := rfl
@[simp] theorem fin56 : (56 : Fin 66).val = 56 := rfl
@[simp] theorem fin57 : (57 : Fin 66).val = 57 := rfl
@[simp] theorem fin58 : (58 : Fin 66).val = 58 := rfl
@[simp] theorem fin59 : (59 : Fin 66).val = 59 := rfl
@[simp] theorem fin60 : (60 : Fin 66).val = 60 := rfl
@[simp] theorem fin61 : (61 : Fin 66).val = 61 := rfl
@[simp] theorem fin62 : (62 : Fin 66).val = 62 := rfl
@[simp] theorem fin63 : (63 : Fin 66).val = 63 := rfl
@[simp] theorem fin64 : (64 : Fin 66).val = 64 := rfl
@[simp] theorem fin65 : (65 : Fin 66).val = 65 := rfl

def effect (i : Fin 66) (s : Cpu) : Cpu :=
  if i.val = 16 then jump39 s else if i.val = 42 then jump30 s else if i.val = 55 then jump26 s else if i.val = 57 then jump98 s
  else regular i s

theorem wordMask (v : Val) : v &&& 0xffffffffffffffff#64 = v := BitVec.and_allOnes

macro "check_gs_send_partial_step" : tactic =>
  `(tactic| simp [step, Cpu.stopped, *, Op.lockIllegal, Operand.locked,
      show imulrEncodable .q = true by decide, wellFormed2, Operand.isMem, Cpu.readOperand,
      Cpu.writeOperand, Cpu.getReg, Cpu.readMem, Ea.addr, Ea.offset, Regs.get,
      effect,regular, shiftRight, shiftLeft, cmp, zero, plus, VarintPut.X86_64.write_byte, branch, callEffect, Cpu.push, load, store, Flags.shiftCount, Flags.addResult, Flags.subResult,
      BitVec.zero_sub, BitVec.and_self, Value.trunc, Size.mask, BitVec.and_allOnes, wordMask,
      Value.signExt, BitVec.signExtend_eq, Cpu.writeMem, Scale.toVal, Flags.inc, Flags.dec,
      ShellSize.X86_64.imul_low, ShellSize.X86_64.multiplied, BitVec.add_assoc])

end Libp2p.GSSendPartial.X86_64
