import Proofs.MsPutX86_64Steps
import Proofs.OnStreamCloseX86_64Steps
import Proofs.VarintPutX86_64
import Models.GSSendSubX86_64
import Proofs.ShellSizeX86_64Steps
import Proofs.ShellAddressX86_64Steps

namespace Libp2p.GSSendSub.X86_64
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

def regular (i : Fin 94) (s : Cpu) : Cpu :=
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
  | 12 => load s .rdx (s.regs.rsi+64) 4
  | 13 => plus s .rcx s.regs.rcx s.regs.rdx 3
  | 14 => plus s .rcx s.regs.rcx s.regs.rdx 3
  | 15 => load s .rdx (s.regs.rsi+72) 4
  | 16 => plus s .rcx s.regs.rcx s.regs.rdx 3
  | 17 => plus s .rcx s.regs.rcx s.regs.rdx 3
  | 18 => load s .rdx (s.regs.rsi+56) 4
  | 19 => plus s .rcx s.regs.rcx 1 4
  | 20 => plus s .rcx s.regs.rcx 1 4
  | 21 => shiftRight s .rdx s.regs.rdx 7 4
  | 22 => (s.undefBit.2.setFlags (Flags.logic .q s.regs.rdx s.undefBit.1 s.flags)).setRip (s.rip+3)
  | 23 => branch s .ne (-13)
  | 24 => store s (s.regs.rsi+16) s.regs.rcx 4
  | 25 => (s.setReg .d .rdx 1).setRip (s.rip+5)
  | 26 => store s (s.regs.rsi+24) s.regs.rdx 4
  | 27 => callEffect 56617 s
  | 28 => load s .rsi (s.regs.rsp+8) 5
  | 29 => load s .rdx (s.regs.rsi+8) 4
  | 30 => (s.undefBit.2.setFlags (Flags.logic .q s.regs.rdx s.undefBit.1 s.flags)).setRip (s.rip+3)
  | 31 => if Cc.e.eval s.flags then s.setRipChecked (s.rip+6+206) else s.setRip (s.rip+6)
  | 32 => load s .rdi s.regs.rsp 4
  | 33 => plus s .rdx s.regs.rdx s.regs.rdi 3
  | 34 => ({s with mem := s.mem.write s.regs.rdx 8} : Cpu).setRip (s.rip+3)
  | 35 => plus s .rdx s.regs.rdx 1 4
  | 36 => load s .rcx (s.regs.rsi+56) 4
  | 37 => cmp s .q s.regs.rcx 128 7
  | 38 => branch s .b (21)
  | 39 => (s.setReg .q .rax s.regs.rcx).setRip (s.rip+3)
  | 40 => ((s.undefBit.2.setFlags (Flags.logic .q (s.regs.rax ||| 128) s.undefBit.1 s.flags)).setReg .q .rax (s.regs.rax ||| 128)).setRip (s.rip+6)
  | 41 => ({s with mem := s.mem.write s.regs.rdx (s.regs.rax.truncate 8)} : Cpu).setRip (s.rip+2)
  | 42 => plus s .rdx s.regs.rdx 1 4
  | 43 => shiftRight s .rcx s.regs.rcx 7 4
  | 44 => s.setRipChecked (s.rip+2+(-30))
  | 45 => ({s with mem := s.mem.write s.regs.rdx (s.regs.rcx.truncate 8)} : Cpu).setRip (s.rip+2)
  | 46 => plus s .rdx s.regs.rdx 1 4
  | 47 => ({s with mem := s.mem.write s.regs.rdx 18} : Cpu).setRip (s.rip+3)
  | 48 => plus s .rdx s.regs.rdx 1 4
  | 49 => load s .rcx (s.regs.rsi+48) 4
  | 50 => plus s .rcx s.regs.rcx s.regs.rdi 3
  | 51 => load s .rcx (s.regs.rcx+16) 4
  | 52 => cmp s .q s.regs.rcx 128 7
  | 53 => branch s .b (21)
  | 54 => (s.setReg .q .rax s.regs.rcx).setRip (s.rip+3)
  | 55 => ((s.undefBit.2.setFlags (Flags.logic .q (s.regs.rax ||| 128) s.undefBit.1 s.flags)).setReg .q .rax (s.regs.rax ||| 128)).setRip (s.rip+6)
  | 56 => ({s with mem := s.mem.write s.regs.rdx (s.regs.rax.truncate 8)} : Cpu).setRip (s.rip+2)
  | 57 => plus s .rdx s.regs.rdx 1 4
  | 58 => shiftRight s .rcx s.regs.rcx 7 4
  | 59 => s.setRipChecked (s.rip+2+(-30))
  | 60 => ({s with mem := s.mem.write s.regs.rdx (s.regs.rcx.truncate 8)} : Cpu).setRip (s.rip+2)
  | 61 => plus s .rdx s.regs.rdx 1 4
  | 62 => load s .rcx (s.regs.rsi+48) 4
  | 63 => plus s .rcx s.regs.rcx s.regs.rdi 3
  | 64 => load s .rax (s.regs.rcx+16) 4
  | 65 => plus s .rcx s.regs.rcx 32 4
  | 66 => (s.undefBit.2.setFlags (Flags.logic .q s.regs.rax s.undefBit.1 s.flags)).setRip (s.rip+3)
  | 67 => branch s .e (21)
  | 68 => (s.setReg .d .r8 ((s.mem.read s.regs.rcx).setWidth 64)).setRip (s.rip+4)
  | 69 => ({s with mem := s.mem.write s.regs.rdx (s.regs.r8.truncate 8)} : Cpu).setRip (s.rip+3)
  | 70 => plus s .rcx s.regs.rcx 1 4
  | 71 => plus s .rdx s.regs.rdx 1 4
  | 72 => ((s.setFlags (Flags.sub .q s.regs.rax 1 s.flags)).setReg .q .rax (s.regs.rax-1)).setRip (s.rip+4)
  | 73 => s.setRipChecked (s.rip+2+(-26))
  | 74 => load s .rcx (s.regs.rsi+64) 4
  | 75 => (s.undefBit.2.setFlags (Flags.logic .q s.regs.rcx s.undefBit.1 s.flags)).setRip (s.rip+3)
  | 76 => branch s .e (13)
  | 77 => ({s with mem := s.mem.write s.regs.rdx 24} : Cpu).setRip (s.rip+3)
  | 78 => plus s .rdx s.regs.rdx 1 4
  | 79 => ({s with mem := s.mem.write s.regs.rdx (s.regs.rcx.truncate 8)} : Cpu).setRip (s.rip+2)
  | 80 => plus s .rdx s.regs.rdx 1 4
  | 81 => load s .rcx (s.regs.rsi+72) 4
  | 82 => (s.undefBit.2.setFlags (Flags.logic .q s.regs.rcx s.undefBit.1 s.flags)).setRip (s.rip+3)
  | 83 => branch s .e (13)
  | 84 => ({s with mem := s.mem.write s.regs.rdx 32} : Cpu).setRip (s.rip+3)
  | 85 => plus s .rdx s.regs.rdx 1 4
  | 86 => ({s with mem := s.mem.write s.regs.rdx (s.regs.rcx.truncate 8)} : Cpu).setRip (s.rip+2)
  | 87 => plus s .rdx s.regs.rdx 1 4
  | 88 => load s .rcx (s.regs.rsi+40) 4
  | 89 => store s (s.regs.rsi+8) s.regs.rcx 4
  | 90 => callEffect (-695) s
  | 91 => zero s .rax 2
  | 92 => plus s .rsp s.regs.rsp 24 4
  | _ => (s.setReg .q .rsp (p + 8)).setRip (s.mem.readSize .q p)

@[simp] theorem fin0 : (0 : Fin 94).val = 0 := rfl
@[simp] theorem fin1 : (1 : Fin 94).val = 1 := rfl
@[simp] theorem fin2 : (2 : Fin 94).val = 2 := rfl
@[simp] theorem fin3 : (3 : Fin 94).val = 3 := rfl
@[simp] theorem fin4 : (4 : Fin 94).val = 4 := rfl
@[simp] theorem fin5 : (5 : Fin 94).val = 5 := rfl
@[simp] theorem fin6 : (6 : Fin 94).val = 6 := rfl
@[simp] theorem fin7 : (7 : Fin 94).val = 7 := rfl
@[simp] theorem fin8 : (8 : Fin 94).val = 8 := rfl
@[simp] theorem fin9 : (9 : Fin 94).val = 9 := rfl
@[simp] theorem fin10 : (10 : Fin 94).val = 10 := rfl
@[simp] theorem fin11 : (11 : Fin 94).val = 11 := rfl
@[simp] theorem fin12 : (12 : Fin 94).val = 12 := rfl
@[simp] theorem fin13 : (13 : Fin 94).val = 13 := rfl
@[simp] theorem fin14 : (14 : Fin 94).val = 14 := rfl
@[simp] theorem fin15 : (15 : Fin 94).val = 15 := rfl
@[simp] theorem fin16 : (16 : Fin 94).val = 16 := rfl
@[simp] theorem fin17 : (17 : Fin 94).val = 17 := rfl
@[simp] theorem fin18 : (18 : Fin 94).val = 18 := rfl
@[simp] theorem fin19 : (19 : Fin 94).val = 19 := rfl
@[simp] theorem fin20 : (20 : Fin 94).val = 20 := rfl
@[simp] theorem fin21 : (21 : Fin 94).val = 21 := rfl
@[simp] theorem fin22 : (22 : Fin 94).val = 22 := rfl
@[simp] theorem fin23 : (23 : Fin 94).val = 23 := rfl
@[simp] theorem fin24 : (24 : Fin 94).val = 24 := rfl
@[simp] theorem fin25 : (25 : Fin 94).val = 25 := rfl
@[simp] theorem fin26 : (26 : Fin 94).val = 26 := rfl
@[simp] theorem fin27 : (27 : Fin 94).val = 27 := rfl
@[simp] theorem fin28 : (28 : Fin 94).val = 28 := rfl
@[simp] theorem fin29 : (29 : Fin 94).val = 29 := rfl
@[simp] theorem fin30 : (30 : Fin 94).val = 30 := rfl
@[simp] theorem fin31 : (31 : Fin 94).val = 31 := rfl
@[simp] theorem fin32 : (32 : Fin 94).val = 32 := rfl
@[simp] theorem fin33 : (33 : Fin 94).val = 33 := rfl
@[simp] theorem fin34 : (34 : Fin 94).val = 34 := rfl
@[simp] theorem fin35 : (35 : Fin 94).val = 35 := rfl
@[simp] theorem fin36 : (36 : Fin 94).val = 36 := rfl
@[simp] theorem fin37 : (37 : Fin 94).val = 37 := rfl
@[simp] theorem fin38 : (38 : Fin 94).val = 38 := rfl
@[simp] theorem fin39 : (39 : Fin 94).val = 39 := rfl
@[simp] theorem fin40 : (40 : Fin 94).val = 40 := rfl
@[simp] theorem fin41 : (41 : Fin 94).val = 41 := rfl
@[simp] theorem fin42 : (42 : Fin 94).val = 42 := rfl
@[simp] theorem fin43 : (43 : Fin 94).val = 43 := rfl
@[simp] theorem fin44 : (44 : Fin 94).val = 44 := rfl
@[simp] theorem fin45 : (45 : Fin 94).val = 45 := rfl
@[simp] theorem fin46 : (46 : Fin 94).val = 46 := rfl
@[simp] theorem fin47 : (47 : Fin 94).val = 47 := rfl
@[simp] theorem fin48 : (48 : Fin 94).val = 48 := rfl
@[simp] theorem fin49 : (49 : Fin 94).val = 49 := rfl
@[simp] theorem fin50 : (50 : Fin 94).val = 50 := rfl
@[simp] theorem fin51 : (51 : Fin 94).val = 51 := rfl
@[simp] theorem fin52 : (52 : Fin 94).val = 52 := rfl
@[simp] theorem fin53 : (53 : Fin 94).val = 53 := rfl
@[simp] theorem fin54 : (54 : Fin 94).val = 54 := rfl
@[simp] theorem fin55 : (55 : Fin 94).val = 55 := rfl
@[simp] theorem fin56 : (56 : Fin 94).val = 56 := rfl
@[simp] theorem fin57 : (57 : Fin 94).val = 57 := rfl
@[simp] theorem fin58 : (58 : Fin 94).val = 58 := rfl
@[simp] theorem fin59 : (59 : Fin 94).val = 59 := rfl
@[simp] theorem fin60 : (60 : Fin 94).val = 60 := rfl
@[simp] theorem fin61 : (61 : Fin 94).val = 61 := rfl
@[simp] theorem fin62 : (62 : Fin 94).val = 62 := rfl
@[simp] theorem fin63 : (63 : Fin 94).val = 63 := rfl
@[simp] theorem fin64 : (64 : Fin 94).val = 64 := rfl
@[simp] theorem fin65 : (65 : Fin 94).val = 65 := rfl
@[simp] theorem fin66 : (66 : Fin 94).val = 66 := rfl
@[simp] theorem fin67 : (67 : Fin 94).val = 67 := rfl
@[simp] theorem fin68 : (68 : Fin 94).val = 68 := rfl
@[simp] theorem fin69 : (69 : Fin 94).val = 69 := rfl
@[simp] theorem fin70 : (70 : Fin 94).val = 70 := rfl
@[simp] theorem fin71 : (71 : Fin 94).val = 71 := rfl
@[simp] theorem fin72 : (72 : Fin 94).val = 72 := rfl
@[simp] theorem fin73 : (73 : Fin 94).val = 73 := rfl
@[simp] theorem fin74 : (74 : Fin 94).val = 74 := rfl
@[simp] theorem fin75 : (75 : Fin 94).val = 75 := rfl
@[simp] theorem fin76 : (76 : Fin 94).val = 76 := rfl
@[simp] theorem fin77 : (77 : Fin 94).val = 77 := rfl
@[simp] theorem fin78 : (78 : Fin 94).val = 78 := rfl
@[simp] theorem fin79 : (79 : Fin 94).val = 79 := rfl
@[simp] theorem fin80 : (80 : Fin 94).val = 80 := rfl
@[simp] theorem fin81 : (81 : Fin 94).val = 81 := rfl
@[simp] theorem fin82 : (82 : Fin 94).val = 82 := rfl
@[simp] theorem fin83 : (83 : Fin 94).val = 83 := rfl
@[simp] theorem fin84 : (84 : Fin 94).val = 84 := rfl
@[simp] theorem fin85 : (85 : Fin 94).val = 85 := rfl
@[simp] theorem fin86 : (86 : Fin 94).val = 86 := rfl
@[simp] theorem fin87 : (87 : Fin 94).val = 87 := rfl
@[simp] theorem fin88 : (88 : Fin 94).val = 88 := rfl
@[simp] theorem fin89 : (89 : Fin 94).val = 89 := rfl
@[simp] theorem fin90 : (90 : Fin 94).val = 90 := rfl
@[simp] theorem fin91 : (91 : Fin 94).val = 91 := rfl
@[simp] theorem fin92 : (92 : Fin 94).val = 92 := rfl
@[simp] theorem fin93 : (93 : Fin 94).val = 93 := rfl

def effect (i : Fin 94) (s : Cpu) : Cpu :=
  if i.val = 73 then jump26 s
  else if i.val = 44 ∨ i.val = 59 then jump30 s
  else regular i s

theorem wordMask (v : Val) : v &&& 0xffffffffffffffff#64 = v := BitVec.and_allOnes

macro "check_gs_send_sub_step" : tactic =>
  `(tactic| simp [step, Cpu.stopped, *, Op.lockIllegal, Operand.locked,
      show imulrEncodable .q = true by decide, wellFormed2, Operand.isMem, Cpu.readOperand,
      Cpu.writeOperand, Cpu.getReg, Cpu.readMem, Ea.addr, Ea.offset, Regs.get,
      effect,regular, shiftRight, shiftLeft, cmp, zero, plus, VarintPut.X86_64.write_byte, branch, callEffect, Cpu.push, load, store, Flags.shiftCount, Flags.addResult, Flags.subResult,
      BitVec.zero_sub, BitVec.and_self, Value.trunc, Size.mask, BitVec.and_allOnes, wordMask,
      Value.signExt, BitVec.signExtend_eq, Cpu.writeMem, Scale.toVal, Flags.inc, Flags.dec,
      ShellSize.X86_64.imul_low, ShellSize.X86_64.multiplied, BitVec.add_assoc])

end Libp2p.GSSendSub.X86_64
