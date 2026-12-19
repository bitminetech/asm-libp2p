import Proofs.MsPutX86_64Steps
import Proofs.OnStreamCloseX86_64Steps
import Proofs.VarintPutX86_64
import Models.OnUnsubscribeX86_64
import Proofs.ShellSizeX86_64Steps
import Proofs.ShellAddressX86_64Steps

namespace Libp2p.OnUnsubscribe.X86_64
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

def effect (i : Fin 97) (s : Cpu) : Cpu :=
  let p := s.regs.rsp
  match i.val with
  | 0 => ((s.setFlags (Flags.sub .q s.regs.rsp 136 s.flags)).setReg .q .rsp (s.regs.rsp-136)).setRip (s.rip+7)
  | 1 => store s (s.regs.rsp+16) s.regs.rsi 5
  | 2 => store s (s.regs.rsp+112) s.regs.rdx 5
  | 3 => load s .r8 (s.regs.rdi+16) 4
  | 4 => (s.setReg .q .r9 (s.regs.rdi+24)).setRip (s.rip+4)
  | 5 => load s .r10 (s.regs.rsi+1352) 7
  | 6 => plus s .rsi s.regs.rsi (s.mem.readSize .q (s.regs.rsi+1344)) 7
  | 7 => zero s .rdi 2
  | 8 =>
    let v := s.regs.r10 &&& s.regs.r10
    let next := s.undefBit.2.setFlags (Flags.logic .q v s.undefBit.1 s.flags)
    next.setRip (s.rip+3)
  | 9 => if Cc.e.eval s.flags then s.setRip (s.rip + 6 + 384) else s.setRip (s.rip+6)
  | 10 => load s .rax s.regs.rsi 3
  | 11 =>
    let v := s.regs.rax &&& s.regs.rax
    let next := s.undefBit.2.setFlags (Flags.logic .q v s.undefBit.1 s.flags)
    next.setRip (s.rip+3)
  | 12 => if Cc.e.eval s.flags then s.setRip (s.rip + 2 + 41) else s.setRip (s.rip+2)
  | 13 => load s .rax (s.regs.rsi+16) 4
  | 14 => (s.setFlags (Flags.sub .q s.regs.rax s.regs.r8 s.flags)).setRip (s.rip+3)
  | 15 => if Cc.ne.eval s.flags then s.setRip (s.rip + 2 + 32) else s.setRip (s.rip+2)
  | 16 => (s.setReg .q .rdx (s.regs.rsi+32)).setRip (s.rip+4)
  | 17 => zero s .rcx 2
  | 18 => (s.setFlags (Flags.sub .q s.regs.rcx s.regs.r8 s.flags)).setRip (s.rip+3)
  | 19 => if Cc.e.eval s.flags then s.setRip (s.rip + 2 + 38) else s.setRip (s.rip+2)
  | 20 => (s.setReg .d .rax (Value.zext .b (s.mem.readSize .b (s.regs.r9+s.regs.rcx)))).setRip (s.rip+5)
  | 21 => (s.setReg .d .r11 (Value.zext .b (s.mem.readSize .b (s.regs.rdx+s.regs.rcx)))).setRip (s.rip+5)
  | 22 => (s.setFlags (Flags.sub .q s.regs.rax s.regs.r11 s.flags)).setRip (s.rip+3)
  | 23 => if Cc.ne.eval s.flags then s.setRip (s.rip + 2 + 6) else s.setRip (s.rip+2)
  | 24 => plus s .rcx s.regs.rcx 1 4
  | 25 => s.setRip (s.rip + 2 + (-26))
  | 26 => plus s .rdi s.regs.rdi 1 4
  | 27 => plus s .rsi s.regs.rsi 456 7
  | 28 => ((s.setFlags (Flags.sub .q s.regs.r10 1 s.flags)).setReg .q .r10 (s.regs.r10-1)).setRip (s.rip+4)
  | 29 => s.setRip (s.rip + 2 + (-75))
  | 30 => load s .rax (s.regs.rsi+8) 4
  | 31 =>
    let v := s.regs.rax &&& 1
    let next := s.undefBit.2.setFlags (Flags.logic .q v s.undefBit.1 s.flags)
    next.setRip (s.rip+6)
  | 32 => if Cc.e.eval s.flags then s.setRip (s.rip + 6 + 302) else s.setRip (s.rip+6)
  | 33 =>
    let v := s.regs.rax &&& 18446744073709551602
    let next := s.undefBit.2.setFlags (Flags.logic .q v s.undefBit.1 s.flags)
    (next.setReg .q .rax v).setRip (s.rip+4)
  | 34 => store s (s.regs.rsi+8) s.regs.rax 4
  | 35 => store s (s.regs.rsp+24) s.regs.rsi 5
  | 36 => store s (s.regs.rsp+88) s.regs.rdi 5
  | 37 => load s .r8 (s.regs.rsp+16) 5
  | 38 => ((s.setFlags (Flags.sub .q s.regs.rsi s.regs.r8 s.flags)).setReg .q .rsi (s.regs.rsi-s.regs.r8)).setRip (s.rip+3)
  | 39 => store s (s.regs.rsp+72) s.regs.rsi 5
  | 40 => load s .r9 (s.regs.r8+1328) 7
  | 41 => store s (s.regs.rsp+56) s.regs.r9 5
  | 42 => load s .r9 (s.regs.r8+1336) 7
  | 43 => store s (s.regs.rsp+64) s.regs.r9 5
  | 44 => load s .r10 (s.regs.r8+1352) 7
  | 45 => shiftLeft s .r10 s.regs.r10 6 4
  | 46 => store s (s.regs.rsp+40) s.regs.r10 5
  | 47 => load s .r10 (s.regs.r8+1360) 7
  | 48 => plus s .r10 s.regs.r10 s.regs.r8 3
  | 49 => shiftLeft s .rdi s.regs.rdi 6 4
  | 50 => plus s .rdi s.regs.rdi s.regs.r10 3
  | 51 => load s .rdx (s.regs.rsp+112) 5
  | 52 => load s .r10 s.regs.rdx 3
  | 53 => store s (s.regs.rsp+96) s.regs.r10 5
  | 54 => load s .r10 (s.regs.r8+840) 7
  | 55 => store s (s.regs.rsp+104) s.regs.r10 5
  | 56 => zero s .rcx 2
  | 57 =>
    let v := s.regs.r9 &&& s.regs.r9
    let next := s.undefBit.2.setFlags (Flags.logic .q v s.undefBit.1 s.flags)
    next.setRip (s.rip+3)
  | 58 => if Cc.e.eval s.flags then s.setRip (s.rip + 2 + 101) else s.setRip (s.rip+2)
  | 59 => load s .r10 s.regs.rdi 3
  | 60 =>
    let v := s.regs.r10 &&& 2
    let next := s.undefBit.2.setFlags (Flags.logic .q v s.undefBit.1 s.flags)
    (next.setReg .q .r10 v).setRip (s.rip+4)
  | 61 => if Cc.e.eval s.flags then s.setRip (s.rip + 2 + 77) else s.setRip (s.rip+2)
  | 62 => store s (s.regs.rsp+32) s.regs.rdi 5
  | 63 => store s (s.regs.rsp+48) s.regs.r9 5
  | 64 => store s (s.regs.rsp+80) s.regs.rcx 5
  | 65 => load s .rdi (s.regs.rsp+16) 5
  | 66 => (s.setReg .q .rsi (s.regs.rsp+80)).setRip (s.rip+5)
  | 67 => callEffect (-32675) s
  | 68 => load s .rdi (s.regs.rsp+32) 5
  | 69 => load s .rsi (s.regs.rsp+24) 5
  | 70 => (s.setReg .q .rdx (s.regs.rsp+96)).setRip (s.rip+5)
  | 71 => load s .rcx (s.regs.rsp+16) 5
  | 72 => plus s .rcx s.regs.rcx 920 7
  | 73 => callEffect (-29395) s
  | 74 => load s .rdi (s.regs.rsp+32) 5
  | 75 => load s .r9 (s.regs.rsp+48) 5
  | 76 => load s .rcx (s.regs.rsp+80) 5
  | 77 => plus s .rdi s.regs.rdi (s.mem.readSize .q (s.regs.rsp+40)) 5
  | 78 => ((s.setFlags (Flags.sub .q s.regs.r9 1 s.flags)).setReg .q .r9 (s.regs.r9-1)).setRip (s.rip+4)
  | 79 => plus s .rcx s.regs.rcx 1 4
  | 80 => s.setRip (s.rip + 2 + (-106))
  | 81 => store s (s.regs.rsp+80) 0 9
  | 82 => store s (s.regs.rsp+88) 0 9
  | 83 => store s (s.regs.rsp+96) 0 9
  | 84 => load s .rdi (s.regs.rsp+16) 5
  | 85 => (s.setReg .q .rsi (s.regs.rsp+56)).setRip (s.rip+5)
  | 86 => callEffect (-37643) s
  | 87 => load s .rdi (s.regs.rsp+24) 5
  | 88 => load s .rsi (s.regs.rdi+8) 4
  | 89 =>
    let v := s.regs.rsi ||| (s.mem.readSize .q (s.regs.rdi+312))
    let next := s.undefBit.2.setFlags (Flags.logic .q v s.undefBit.1 s.flags)
    (next.setReg .q .rsi v).setRip (s.rip+7)
  | 90 =>
    let v := s.regs.rsi ||| (s.mem.readSize .q (s.regs.rdi+288))
    let next := s.undefBit.2.setFlags (Flags.logic .q v s.undefBit.1 s.flags)
    (next.setReg .q .rsi v).setRip (s.rip+7)
  | 91 =>
    let v := s.regs.rsi ||| (s.mem.readSize .q (s.regs.rdi+296))
    let next := s.undefBit.2.setFlags (Flags.logic .q v s.undefBit.1 s.flags)
    (next.setReg .q .rsi v).setRip (s.rip+7)
  | 92 => if Cc.ne.eval s.flags then s.setRip (s.rip + 2 + 7) else s.setRip (s.rip+2)
  | 93 => store s s.regs.rdi 0 7
  | 94 => zero s .rax 2
  | 95 => plus s .rsp s.regs.rsp 136 7
  | _ => (s.setReg .q .rsp (p + 8)).setRip (s.mem.readSize .q p)

@[simp] theorem fin0 : (0 : Fin 97).val = 0 := rfl
@[simp] theorem fin1 : (1 : Fin 97).val = 1 := rfl
@[simp] theorem fin2 : (2 : Fin 97).val = 2 := rfl
@[simp] theorem fin3 : (3 : Fin 97).val = 3 := rfl
@[simp] theorem fin4 : (4 : Fin 97).val = 4 := rfl
@[simp] theorem fin5 : (5 : Fin 97).val = 5 := rfl
@[simp] theorem fin6 : (6 : Fin 97).val = 6 := rfl
@[simp] theorem fin7 : (7 : Fin 97).val = 7 := rfl
@[simp] theorem fin8 : (8 : Fin 97).val = 8 := rfl
@[simp] theorem fin9 : (9 : Fin 97).val = 9 := rfl
@[simp] theorem fin10 : (10 : Fin 97).val = 10 := rfl
@[simp] theorem fin11 : (11 : Fin 97).val = 11 := rfl
@[simp] theorem fin12 : (12 : Fin 97).val = 12 := rfl
@[simp] theorem fin13 : (13 : Fin 97).val = 13 := rfl
@[simp] theorem fin14 : (14 : Fin 97).val = 14 := rfl
@[simp] theorem fin15 : (15 : Fin 97).val = 15 := rfl
@[simp] theorem fin16 : (16 : Fin 97).val = 16 := rfl
@[simp] theorem fin17 : (17 : Fin 97).val = 17 := rfl
@[simp] theorem fin18 : (18 : Fin 97).val = 18 := rfl
@[simp] theorem fin19 : (19 : Fin 97).val = 19 := rfl
@[simp] theorem fin20 : (20 : Fin 97).val = 20 := rfl
@[simp] theorem fin21 : (21 : Fin 97).val = 21 := rfl
@[simp] theorem fin22 : (22 : Fin 97).val = 22 := rfl
@[simp] theorem fin23 : (23 : Fin 97).val = 23 := rfl
@[simp] theorem fin24 : (24 : Fin 97).val = 24 := rfl
@[simp] theorem fin25 : (25 : Fin 97).val = 25 := rfl
@[simp] theorem fin26 : (26 : Fin 97).val = 26 := rfl
@[simp] theorem fin27 : (27 : Fin 97).val = 27 := rfl
@[simp] theorem fin28 : (28 : Fin 97).val = 28 := rfl
@[simp] theorem fin29 : (29 : Fin 97).val = 29 := rfl
@[simp] theorem fin30 : (30 : Fin 97).val = 30 := rfl
@[simp] theorem fin31 : (31 : Fin 97).val = 31 := rfl
@[simp] theorem fin32 : (32 : Fin 97).val = 32 := rfl
@[simp] theorem fin33 : (33 : Fin 97).val = 33 := rfl
@[simp] theorem fin34 : (34 : Fin 97).val = 34 := rfl
@[simp] theorem fin35 : (35 : Fin 97).val = 35 := rfl
@[simp] theorem fin36 : (36 : Fin 97).val = 36 := rfl
@[simp] theorem fin37 : (37 : Fin 97).val = 37 := rfl
@[simp] theorem fin38 : (38 : Fin 97).val = 38 := rfl
@[simp] theorem fin39 : (39 : Fin 97).val = 39 := rfl
@[simp] theorem fin40 : (40 : Fin 97).val = 40 := rfl
@[simp] theorem fin41 : (41 : Fin 97).val = 41 := rfl
@[simp] theorem fin42 : (42 : Fin 97).val = 42 := rfl
@[simp] theorem fin43 : (43 : Fin 97).val = 43 := rfl
@[simp] theorem fin44 : (44 : Fin 97).val = 44 := rfl
@[simp] theorem fin45 : (45 : Fin 97).val = 45 := rfl
@[simp] theorem fin46 : (46 : Fin 97).val = 46 := rfl
@[simp] theorem fin47 : (47 : Fin 97).val = 47 := rfl
@[simp] theorem fin48 : (48 : Fin 97).val = 48 := rfl
@[simp] theorem fin49 : (49 : Fin 97).val = 49 := rfl
@[simp] theorem fin50 : (50 : Fin 97).val = 50 := rfl
@[simp] theorem fin51 : (51 : Fin 97).val = 51 := rfl
@[simp] theorem fin52 : (52 : Fin 97).val = 52 := rfl
@[simp] theorem fin53 : (53 : Fin 97).val = 53 := rfl
@[simp] theorem fin54 : (54 : Fin 97).val = 54 := rfl
@[simp] theorem fin55 : (55 : Fin 97).val = 55 := rfl
@[simp] theorem fin56 : (56 : Fin 97).val = 56 := rfl
@[simp] theorem fin57 : (57 : Fin 97).val = 57 := rfl
@[simp] theorem fin58 : (58 : Fin 97).val = 58 := rfl
@[simp] theorem fin59 : (59 : Fin 97).val = 59 := rfl
@[simp] theorem fin60 : (60 : Fin 97).val = 60 := rfl
@[simp] theorem fin61 : (61 : Fin 97).val = 61 := rfl
@[simp] theorem fin62 : (62 : Fin 97).val = 62 := rfl
@[simp] theorem fin63 : (63 : Fin 97).val = 63 := rfl
@[simp] theorem fin64 : (64 : Fin 97).val = 64 := rfl
@[simp] theorem fin65 : (65 : Fin 97).val = 65 := rfl
@[simp] theorem fin66 : (66 : Fin 97).val = 66 := rfl
@[simp] theorem fin67 : (67 : Fin 97).val = 67 := rfl
@[simp] theorem fin68 : (68 : Fin 97).val = 68 := rfl
@[simp] theorem fin69 : (69 : Fin 97).val = 69 := rfl
@[simp] theorem fin70 : (70 : Fin 97).val = 70 := rfl
@[simp] theorem fin71 : (71 : Fin 97).val = 71 := rfl
@[simp] theorem fin72 : (72 : Fin 97).val = 72 := rfl
@[simp] theorem fin73 : (73 : Fin 97).val = 73 := rfl
@[simp] theorem fin74 : (74 : Fin 97).val = 74 := rfl
@[simp] theorem fin75 : (75 : Fin 97).val = 75 := rfl
@[simp] theorem fin76 : (76 : Fin 97).val = 76 := rfl
@[simp] theorem fin77 : (77 : Fin 97).val = 77 := rfl
@[simp] theorem fin78 : (78 : Fin 97).val = 78 := rfl
@[simp] theorem fin79 : (79 : Fin 97).val = 79 := rfl
@[simp] theorem fin80 : (80 : Fin 97).val = 80 := rfl
@[simp] theorem fin81 : (81 : Fin 97).val = 81 := rfl
@[simp] theorem fin82 : (82 : Fin 97).val = 82 := rfl
@[simp] theorem fin83 : (83 : Fin 97).val = 83 := rfl
@[simp] theorem fin84 : (84 : Fin 97).val = 84 := rfl
@[simp] theorem fin85 : (85 : Fin 97).val = 85 := rfl
@[simp] theorem fin86 : (86 : Fin 97).val = 86 := rfl
@[simp] theorem fin87 : (87 : Fin 97).val = 87 := rfl
@[simp] theorem fin88 : (88 : Fin 97).val = 88 := rfl
@[simp] theorem fin89 : (89 : Fin 97).val = 89 := rfl
@[simp] theorem fin90 : (90 : Fin 97).val = 90 := rfl
@[simp] theorem fin91 : (91 : Fin 97).val = 91 := rfl
@[simp] theorem fin92 : (92 : Fin 97).val = 92 := rfl
@[simp] theorem fin93 : (93 : Fin 97).val = 93 := rfl
@[simp] theorem fin94 : (94 : Fin 97).val = 94 := rfl
@[simp] theorem fin95 : (95 : Fin 97).val = 95 := rfl
@[simp] theorem fin96 : (96 : Fin 97).val = 96 := rfl

theorem wordMask (v : Val) : v &&& 0xffffffffffffffff#64 = v := BitVec.and_allOnes

macro "check_on_unsubscribe_step" : tactic =>
  `(tactic| simp [step, Cpu.stopped, *, Op.lockIllegal, Operand.locked,
      show imulrEncodable .q = true by decide, wellFormed2, Operand.isMem, Cpu.readOperand,
      Cpu.writeOperand, Cpu.getReg, Cpu.readMem, Ea.addr, Ea.offset, Regs.get,
      effect,plus,zero,shiftRight,shiftLeft, VarintPut.X86_64.write_byte, callEffect, Cpu.push, load, store, Flags.shiftCount, Flags.addResult, Flags.subResult,
      BitVec.zero_sub, BitVec.and_self, Value.sar, Value.trunc, Size.mask, BitVec.and_allOnes, wordMask,
      Value.signExt, BitVec.signExtend_eq, Cpu.writeMem, Scale.toVal, Flags.inc, Flags.dec,
      ShellSize.X86_64.imul_low, ShellSize.X86_64.multiplied, BitVec.add_assoc])

end Libp2p.OnUnsubscribe.X86_64
