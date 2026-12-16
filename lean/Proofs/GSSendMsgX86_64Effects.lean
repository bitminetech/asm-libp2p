import Proofs.MsPutX86_64Steps
import Proofs.OnStreamCloseX86_64Steps
import Proofs.VarintPutX86_64
import Models.GSSendMsgX86_64
import Proofs.ShellSizeX86_64Steps
import Proofs.ShellAddressX86_64Steps

namespace Libp2p.GSSendMsg.X86_64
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

def jump30 (s : Cpu) := s.setRipChecked (s.rip+2+(-30))
def jump26 (s : Cpu) := s.setRipChecked (s.rip+2+(-26))

def regular (i : Fin 86) (s : Cpu) : Cpu :=
  let p := s.regs.rsp
  match i.val with
  | 0 => ((s.setFlags (Flags.sub .q s.regs.rsp 24 s.flags)).setReg .q .rsp (s.regs.rsp-24)).setRip (s.rip+4)
  | 1 => store s s.regs.rsp s.regs.rdi 4
  | 2 => store s (s.regs.rsp+8) s.regs.rsi 5
  | 3 => load s .rdx (s.regs.rsi+48) 4
  | 4 => plus s .rdx s.regs.rdx s.regs.rdi 3
  | 5 => load s .rdx (s.regs.rdx+16) 4
  | 6 => (s.setReg .q .rcx s.regs.rdx).setRip (s.rip+3)
  | 7 => plus s .rcx s.regs.rcx 1 4
  | 8 => plus s .rcx s.regs.rcx 1 4
  | 9 => shiftRight s .rdx s.regs.rdx 7 4
  | 10 => (s.undefBit.2.setFlags (Flags.logic .q s.regs.rdx s.undefBit.1 s.flags)).setRip (s.rip+3)
  | 11 => branch s .ne (-13)
  | 12 => load s .rdx (s.regs.rsi+56) 4
  | 13 => plus s .rcx s.regs.rcx s.regs.rdx 3
  | 14 => plus s .rcx s.regs.rcx 1 4
  | 15 => plus s .rcx s.regs.rcx 1 4
  | 16 => shiftRight s .rdx s.regs.rdx 7 4
  | 17 => (s.undefBit.2.setFlags (Flags.logic .q s.regs.rdx s.undefBit.1 s.flags)).setRip (s.rip+3)
  | 18 => branch s .ne (-13)
  | 19 => store s (s.regs.rsi+16) s.regs.rcx 4
  | 20 => (s.setReg .d .rdx 2).setRip (s.rip+5)
  | 21 => store s (s.regs.rsi+24) s.regs.rdx 4
  | 22 => callEffect 56186 s
  | 23 => load s .rsi (s.regs.rsp+8) 5
  | 24 => load s .rdx (s.regs.rsi+8) 4
  | 25 => (s.undefBit.2.setFlags (Flags.logic .q s.regs.rdx s.undefBit.1 s.flags)).setRip (s.rip+3)
  | 26 => if Cc.e.eval s.flags then s.setRipChecked (s.rip+6+199) else s.setRip (s.rip+6)
  | 27 => load s .rdi s.regs.rsp 4
  | 28 => plus s .rdx s.regs.rdx s.regs.rdi 3
  | 29 => ({s with mem := s.mem.write s.regs.rdx 18} : Cpu).setRip (s.rip+3)
  | 30 => plus s .rdx s.regs.rdx 1 4
  | 31 => load s .rcx (s.regs.rsi+56) 4
  | 32 => cmp s .q s.regs.rcx 128 7
  | 33 => branch s .b (21)
  | 34 => (s.setReg .q .rax s.regs.rcx).setRip (s.rip+3)
  | 35 => ((s.undefBit.2.setFlags (Flags.logic .q (s.regs.rax ||| 128) s.undefBit.1 s.flags)).setReg .q .rax (s.regs.rax ||| 128)).setRip (s.rip+6)
  | 36 => ({s with mem := s.mem.write s.regs.rdx (s.regs.rax.truncate 8)} : Cpu).setRip (s.rip+2)
  | 37 => plus s .rdx s.regs.rdx 1 4
  | 38 => shiftRight s .rcx s.regs.rcx 7 4
  | 39 => s.setRipChecked (s.rip+2+(-30))
  | 40 => ({s with mem := s.mem.write s.regs.rdx (s.regs.rcx.truncate 8)} : Cpu).setRip (s.rip+2)
  | 41 => plus s .rdx s.regs.rdx 1 4
  | 42 => load s .rcx (s.regs.rsi+64) 4
  | 43 => plus s .rcx s.regs.rcx s.regs.rdi 3
  | 44 => load s .rax (s.regs.rsi+56) 4
  | 45 => (s.undefBit.2.setFlags (Flags.logic .q s.regs.rax s.undefBit.1 s.flags)).setRip (s.rip+3)
  | 46 => branch s .e (21)
  | 47 => (s.setReg .d .r8 ((s.mem.read s.regs.rcx).setWidth 64)).setRip (s.rip+4)
  | 48 => ({s with mem := s.mem.write s.regs.rdx (s.regs.r8.truncate 8)} : Cpu).setRip (s.rip+3)
  | 49 => plus s .rcx s.regs.rcx 1 4
  | 50 => plus s .rdx s.regs.rdx 1 4
  | 51 => ((s.setFlags (Flags.sub .q s.regs.rax 1 s.flags)).setReg .q .rax (s.regs.rax-1)).setRip (s.rip+4)
  | 52 => s.setRipChecked (s.rip+2+(-26))
  | 53 => ({s with mem := s.mem.write s.regs.rdx 34} : Cpu).setRip (s.rip+3)
  | 54 => plus s .rdx s.regs.rdx 1 4
  | 55 => load s .rcx (s.regs.rsi+48) 4
  | 56 => plus s .rcx s.regs.rcx s.regs.rdi 3
  | 57 => load s .rcx (s.regs.rcx+16) 4
  | 58 => cmp s .q s.regs.rcx 128 7
  | 59 => branch s .b (21)
  | 60 => (s.setReg .q .rax s.regs.rcx).setRip (s.rip+3)
  | 61 => ((s.undefBit.2.setFlags (Flags.logic .q (s.regs.rax ||| 128) s.undefBit.1 s.flags)).setReg .q .rax (s.regs.rax ||| 128)).setRip (s.rip+6)
  | 62 => ({s with mem := s.mem.write s.regs.rdx (s.regs.rax.truncate 8)} : Cpu).setRip (s.rip+2)
  | 63 => plus s .rdx s.regs.rdx 1 4
  | 64 => shiftRight s .rcx s.regs.rcx 7 4
  | 65 => s.setRipChecked (s.rip+2+(-30))
  | 66 => ({s with mem := s.mem.write s.regs.rdx (s.regs.rcx.truncate 8)} : Cpu).setRip (s.rip+2)
  | 67 => plus s .rdx s.regs.rdx 1 4
  | 68 => load s .rcx (s.regs.rsi+48) 4
  | 69 => plus s .rcx s.regs.rcx s.regs.rdi 3
  | 70 => load s .rax (s.regs.rcx+16) 4
  | 71 => plus s .rcx s.regs.rcx 32 4
  | 72 => (s.undefBit.2.setFlags (Flags.logic .q s.regs.rax s.undefBit.1 s.flags)).setRip (s.rip+3)
  | 73 => branch s .e (21)
  | 74 => (s.setReg .d .r8 ((s.mem.read s.regs.rcx).setWidth 64)).setRip (s.rip+4)
  | 75 => ({s with mem := s.mem.write s.regs.rdx (s.regs.r8.truncate 8)} : Cpu).setRip (s.rip+3)
  | 76 => plus s .rcx s.regs.rcx 1 4
  | 77 => plus s .rdx s.regs.rdx 1 4
  | 78 => ((s.setFlags (Flags.sub .q s.regs.rax 1 s.flags)).setReg .q .rax (s.regs.rax-1)).setRip (s.rip+4)
  | 79 => s.setRipChecked (s.rip+2+(-26))
  | 80 => load s .rcx (s.regs.rsi+40) 4
  | 81 => store s (s.regs.rsi+8) s.regs.rcx 4
  | 82 => callEffect (-1119) s
  | 83 => zero s .rax 2
  | 84 => plus s .rsp s.regs.rsp 24 4
  | _ => (s.setReg .q .rsp (p + 8)).setRip (s.mem.readSize .q p)

@[simp] theorem fin0 : (0 : Fin 86).val = 0 := rfl
@[simp] theorem fin1 : (1 : Fin 86).val = 1 := rfl
@[simp] theorem fin2 : (2 : Fin 86).val = 2 := rfl
@[simp] theorem fin3 : (3 : Fin 86).val = 3 := rfl
@[simp] theorem fin4 : (4 : Fin 86).val = 4 := rfl
@[simp] theorem fin5 : (5 : Fin 86).val = 5 := rfl
@[simp] theorem fin6 : (6 : Fin 86).val = 6 := rfl
@[simp] theorem fin7 : (7 : Fin 86).val = 7 := rfl
@[simp] theorem fin8 : (8 : Fin 86).val = 8 := rfl
@[simp] theorem fin9 : (9 : Fin 86).val = 9 := rfl
@[simp] theorem fin10 : (10 : Fin 86).val = 10 := rfl
@[simp] theorem fin11 : (11 : Fin 86).val = 11 := rfl
@[simp] theorem fin12 : (12 : Fin 86).val = 12 := rfl
@[simp] theorem fin13 : (13 : Fin 86).val = 13 := rfl
@[simp] theorem fin14 : (14 : Fin 86).val = 14 := rfl
@[simp] theorem fin15 : (15 : Fin 86).val = 15 := rfl
@[simp] theorem fin16 : (16 : Fin 86).val = 16 := rfl
@[simp] theorem fin17 : (17 : Fin 86).val = 17 := rfl
@[simp] theorem fin18 : (18 : Fin 86).val = 18 := rfl
@[simp] theorem fin19 : (19 : Fin 86).val = 19 := rfl
@[simp] theorem fin20 : (20 : Fin 86).val = 20 := rfl
@[simp] theorem fin21 : (21 : Fin 86).val = 21 := rfl
@[simp] theorem fin22 : (22 : Fin 86).val = 22 := rfl
@[simp] theorem fin23 : (23 : Fin 86).val = 23 := rfl
@[simp] theorem fin24 : (24 : Fin 86).val = 24 := rfl
@[simp] theorem fin25 : (25 : Fin 86).val = 25 := rfl
@[simp] theorem fin26 : (26 : Fin 86).val = 26 := rfl
@[simp] theorem fin27 : (27 : Fin 86).val = 27 := rfl
@[simp] theorem fin28 : (28 : Fin 86).val = 28 := rfl
@[simp] theorem fin29 : (29 : Fin 86).val = 29 := rfl
@[simp] theorem fin30 : (30 : Fin 86).val = 30 := rfl
@[simp] theorem fin31 : (31 : Fin 86).val = 31 := rfl
@[simp] theorem fin32 : (32 : Fin 86).val = 32 := rfl
@[simp] theorem fin33 : (33 : Fin 86).val = 33 := rfl
@[simp] theorem fin34 : (34 : Fin 86).val = 34 := rfl
@[simp] theorem fin35 : (35 : Fin 86).val = 35 := rfl
@[simp] theorem fin36 : (36 : Fin 86).val = 36 := rfl
@[simp] theorem fin37 : (37 : Fin 86).val = 37 := rfl
@[simp] theorem fin38 : (38 : Fin 86).val = 38 := rfl
@[simp] theorem fin39 : (39 : Fin 86).val = 39 := rfl
@[simp] theorem fin40 : (40 : Fin 86).val = 40 := rfl
@[simp] theorem fin41 : (41 : Fin 86).val = 41 := rfl
@[simp] theorem fin42 : (42 : Fin 86).val = 42 := rfl
@[simp] theorem fin43 : (43 : Fin 86).val = 43 := rfl
@[simp] theorem fin44 : (44 : Fin 86).val = 44 := rfl
@[simp] theorem fin45 : (45 : Fin 86).val = 45 := rfl
@[simp] theorem fin46 : (46 : Fin 86).val = 46 := rfl
@[simp] theorem fin47 : (47 : Fin 86).val = 47 := rfl
@[simp] theorem fin48 : (48 : Fin 86).val = 48 := rfl
@[simp] theorem fin49 : (49 : Fin 86).val = 49 := rfl
@[simp] theorem fin50 : (50 : Fin 86).val = 50 := rfl
@[simp] theorem fin51 : (51 : Fin 86).val = 51 := rfl
@[simp] theorem fin52 : (52 : Fin 86).val = 52 := rfl
@[simp] theorem fin53 : (53 : Fin 86).val = 53 := rfl
@[simp] theorem fin54 : (54 : Fin 86).val = 54 := rfl
@[simp] theorem fin55 : (55 : Fin 86).val = 55 := rfl
@[simp] theorem fin56 : (56 : Fin 86).val = 56 := rfl
@[simp] theorem fin57 : (57 : Fin 86).val = 57 := rfl
@[simp] theorem fin58 : (58 : Fin 86).val = 58 := rfl
@[simp] theorem fin59 : (59 : Fin 86).val = 59 := rfl
@[simp] theorem fin60 : (60 : Fin 86).val = 60 := rfl
@[simp] theorem fin61 : (61 : Fin 86).val = 61 := rfl
@[simp] theorem fin62 : (62 : Fin 86).val = 62 := rfl
@[simp] theorem fin63 : (63 : Fin 86).val = 63 := rfl
@[simp] theorem fin64 : (64 : Fin 86).val = 64 := rfl
@[simp] theorem fin65 : (65 : Fin 86).val = 65 := rfl
@[simp] theorem fin66 : (66 : Fin 86).val = 66 := rfl
@[simp] theorem fin67 : (67 : Fin 86).val = 67 := rfl
@[simp] theorem fin68 : (68 : Fin 86).val = 68 := rfl
@[simp] theorem fin69 : (69 : Fin 86).val = 69 := rfl
@[simp] theorem fin70 : (70 : Fin 86).val = 70 := rfl
@[simp] theorem fin71 : (71 : Fin 86).val = 71 := rfl
@[simp] theorem fin72 : (72 : Fin 86).val = 72 := rfl
@[simp] theorem fin73 : (73 : Fin 86).val = 73 := rfl
@[simp] theorem fin74 : (74 : Fin 86).val = 74 := rfl
@[simp] theorem fin75 : (75 : Fin 86).val = 75 := rfl
@[simp] theorem fin76 : (76 : Fin 86).val = 76 := rfl
@[simp] theorem fin77 : (77 : Fin 86).val = 77 := rfl
@[simp] theorem fin78 : (78 : Fin 86).val = 78 := rfl
@[simp] theorem fin79 : (79 : Fin 86).val = 79 := rfl
@[simp] theorem fin80 : (80 : Fin 86).val = 80 := rfl
@[simp] theorem fin81 : (81 : Fin 86).val = 81 := rfl
@[simp] theorem fin82 : (82 : Fin 86).val = 82 := rfl
@[simp] theorem fin83 : (83 : Fin 86).val = 83 := rfl
@[simp] theorem fin84 : (84 : Fin 86).val = 84 := rfl
@[simp] theorem fin85 : (85 : Fin 86).val = 85 := rfl

def effect (i : Fin 86) (s : Cpu) : Cpu :=
  if i.val = 52 ∨ i.val = 79 then jump26 s
  else if i.val = 39 ∨ i.val = 65 then jump30 s
  else regular i s

theorem wordMask (v : Val) : v &&& 0xffffffffffffffff#64 = v := BitVec.and_allOnes

macro "check_gs_send_msg_step" : tactic =>
  `(tactic| simp [step, Cpu.stopped, *, Op.lockIllegal, Operand.locked,
      show imulrEncodable .q = true by decide, wellFormed2, Operand.isMem, Cpu.readOperand,
      Cpu.writeOperand, Cpu.getReg, Cpu.readMem, Ea.addr, Ea.offset, Regs.get,
      effect,regular, shiftRight, shiftLeft, cmp, zero, plus, VarintPut.X86_64.write_byte, branch, callEffect, Cpu.push, load, store, Flags.shiftCount, Flags.addResult, Flags.subResult,
      BitVec.zero_sub, BitVec.and_self, Value.trunc, Size.mask, BitVec.and_allOnes, wordMask,
      Value.signExt, BitVec.signExtend_eq, Cpu.writeMem, Scale.toVal, Flags.inc, Flags.dec,
      ShellSize.X86_64.imul_low, ShellSize.X86_64.multiplied, BitVec.add_assoc])

end Libp2p.GSSendMsg.X86_64
