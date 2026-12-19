import Proofs.MsPutX86_64Steps
import Proofs.OnStreamCloseX86_64Steps
import Proofs.VarintPutX86_64
import Models.FanoutMaintainX86_64
import Proofs.ShellSizeX86_64Steps
import Proofs.ShellAddressX86_64Steps

namespace Libp2p.FanoutMaintain.X86_64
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

def effect (i : Fin 100) (s : Cpu) : Cpu :=
  let p := s.regs.rsp
  match i.val with
  | 0 => ((s.setFlags (Flags.sub .q s.regs.rsp 88 s.flags)).setReg .q .rsp (s.regs.rsp-88)).setRip (s.rip+4)
  | 1 => store s s.regs.rsp s.regs.rdi 4
  | 2 => store s (s.regs.rsp+8) s.regs.rsi 5
  | 3 => store s (s.regs.rsp+16) s.regs.rdx 5
  | 4 => store s (s.regs.rsp+24) s.regs.rcx 5
  | 5 => store s (s.regs.rsp+32) s.regs.r8 5
  | 6 => store s (s.regs.rsp+40) s.regs.r9 5
  | 7 => load s .rax s.regs.rdx 3
  | 8 => store s (s.regs.rsp+48) s.regs.rax 5
  | 9 => load s .rax (s.regs.rdx+48) 4
  | 10 => store s (s.regs.rsp+56) s.regs.rax 5
  | 11 => load s .rax (s.regs.rdx+40) 4
  | 12 => ((s.setFlags (Flags.sub .q s.regs.rax (s.mem.readSize .q (s.regs.r8+304)) s.flags)).setReg .q .rax (s.regs.rax-(s.mem.readSize .q (s.regs.r8+304)))).setRip (s.rip+7)
  | 13 => load s .r10 (s.regs.rdx+56) 4
  | 14 => (s.setFlags (Flags.sub .q s.regs.r10 s.regs.rax s.flags)).setRip (s.rip+3)
  | 15 => if Cc.ae.eval s.flags then s.setRip (s.rip + 2 + 45) else s.setRip (s.rip+2)
  | 16 => store s s.regs.rdx 0 7
  | 17 => store s (s.regs.rsp+56) 0 9
  | 18 => load s .rax (s.regs.r8+8) 4
  | 19 =>
    let v := s.regs.rax ||| (s.mem.readSize .q (s.regs.r8+312))
    let next := s.undefBit.2.setFlags (Flags.logic .q v s.undefBit.1 s.flags)
    (next.setReg .q .rax v).setRip (s.rip+7)
  | 20 =>
    let v := s.regs.rax ||| (s.mem.readSize .q (s.regs.r8+288))
    let next := s.undefBit.2.setFlags (Flags.logic .q v s.undefBit.1 s.flags)
    (next.setReg .q .rax v).setRip (s.rip+7)
  | 21 => if Cc.ne.eval s.flags then s.setRip (s.rip + 2 + 14) else s.setRip (s.rip+2)
  | 22 => store s s.regs.r8 0 7
  | 23 => s.setRip (s.rip + 2 + 5)
  | 24 => callEffect (-8984) s
  | 25 => load s .rdi s.regs.rsp 4
  | 26 => load s .rsi (s.regs.rsp+8) 5
  | 27 => load s .rdx (s.regs.rsp+16) 5
  | 28 => load s .rcx (s.regs.rsp+24) 5
  | 29 => load s .r8 (s.regs.rsp+32) 5
  | 30 => load s .r9 s.regs.rdx 3
  | 31 => store s (s.regs.r8+296) s.regs.r9 7
  | 32 => load s .r8 (s.regs.rdx+8) 4
  | 33 => load s .rax (s.regs.rsp+48) 5
  | 34 => (s.setReg .q .r10 s.regs.rsi).setRip (s.rip+3)
  | 35 =>
    let v := s.regs.rax
    let next := s.undefBit.2.setFlags (Flags.logic .q v s.undefBit.1 s.flags)
    next.setRip (s.rip+3)
  | 36 => if Cc.e.eval s.flags then s.setRip (s.rip + 2 + 19) else s.setRip (s.rip+2)
  | 37 => load s .r11 s.regs.r10 3
  | 38 =>
    let v := s.regs.r11 &&& 18446744073709551611
    let next := s.undefBit.2.setFlags (Flags.logic .q v s.undefBit.1 s.flags)
    (next.setReg .q .r11 v).setRip (s.rip+4)
  | 39 => store s s.regs.r10 s.regs.r11 3
  | 40 => plus s .r10 s.regs.r10 s.regs.r8 3
  | 41 => ((s.setFlags (Flags.sub .q s.regs.rax 1 s.flags)).setReg .q .rax (s.regs.rax-1)).setRip (s.rip+4)
  | 42 => s.setRip (s.rip + 2 + (-24))
  | 43 => zero s .rax 2
  | 44 => (s.setFlags (Flags.sub .q s.regs.rax s.regs.r9 s.flags)).setRip (s.rip+3)
  | 45 => if Cc.ae.eval s.flags then s.setRip (s.rip + 2 + 27) else s.setRip (s.rip+2)
  | 46 => (s.setReg .d .r10 (s.mem.readSize .d (s.regs.rcx+s.regs.rax*4))).setRip (s.rip+4)
  | 47 => ShellSize.X86_64.multiplied s .r10 s.regs.r10 s.regs.r8 4
  | 48 => plus s .r10 s.regs.r10 s.regs.rsi 3
  | 49 => load s .r11 s.regs.r10 3
  | 50 =>
    let v := s.regs.r11 ||| 4
    let next := s.undefBit.2.setFlags (Flags.logic .q v s.undefBit.1 s.flags)
    (next.setReg .q .r11 v).setRip (s.rip+4)
  | 51 => store s s.regs.r10 s.regs.r11 3
  | 52 => plus s .rax s.regs.rax 1 4
  | 53 => s.setRip (s.rip + 2 + (-32))
  | 54 => load s .rax (s.regs.rsp+56) 5
  | 55 => (s.setFlags (Flags.sub .q s.regs.r9 s.regs.rax s.flags)).setRip (s.rip+3)
  | 56 => if Cc.ae.eval s.flags then s.setRip (s.rip + 6 + 176) else s.setRip (s.rip+6)
  | 57 => ((s.setFlags (Flags.sub .q s.regs.rax s.regs.r9 s.flags)).setReg .q .rax (s.regs.rax-s.regs.r9)).setRip (s.rip+3)
  | 58 => store s (s.regs.rsp+56) s.regs.rax 5
  | 59 => load s .rax (s.regs.rsp+48) 5
  | 60 => store s s.regs.rdx s.regs.rax 3
  | 61 => store s (s.regs.rdx+16) 0 8
  | 62 => store s (s.regs.rdx+24) 4 8
  | 63 => callEffect (-9139) s
  | 64 => load s .rsi (s.regs.rsp+16) 5
  | 65 => load s .rdi (s.regs.rsp+24) 5
  | 66 => load s .rax s.regs.rsi 3
  | 67 => store s (s.regs.rsp+64) 0 9
  | 68 => store s (s.regs.rsp+72) s.regs.rax 5
  | 69 => (s.setReg .q .rsi (s.regs.rsp+64)).setRip (s.rip+5)
  | 70 => load s .rdx (s.regs.rsp+40) 5
  | 71 => callEffect (-72557) s
  | 72 => load s .rdi s.regs.rsp 4
  | 73 => load s .rsi (s.regs.rsp+8) 5
  | 74 => load s .rdx (s.regs.rsp+16) 5
  | 75 => load s .rcx (s.regs.rsp+24) 5
  | 76 => load s .r8 (s.regs.rsp+32) 5
  | 77 => load s .r9 (s.regs.rsp+56) 5
  | 78 => load s .rax (s.regs.rsp+72) 5
  | 79 => (s.setFlags (Flags.sub .q s.regs.rax s.regs.r9 s.flags)).setRip (s.rip+3)
  | 80 => if Cc.ae.eval s.flags then s.setRip (s.rip + 2 + 3) else s.setRip (s.rip+2)
  | 81 => (s.setReg .q .r9 s.regs.rax).setRip (s.rip+3)
  | 82 => load s .rax (s.regs.r8+296) 7
  | 83 => plus s .rax s.regs.rax s.regs.r9 3
  | 84 => store s (s.regs.r8+296) s.regs.rax 7
  | 85 => load s .r8 (s.regs.rdx+8) 4
  | 86 => zero s .rax 2
  | 87 => (s.setFlags (Flags.sub .q s.regs.rax s.regs.r9 s.flags)).setRip (s.rip+3)
  | 88 => if Cc.ae.eval s.flags then s.setRip (s.rip + 2 + 27) else s.setRip (s.rip+2)
  | 89 => (s.setReg .d .r10 (s.mem.readSize .d (s.regs.rcx+s.regs.rax*4))).setRip (s.rip+4)
  | 90 => ShellSize.X86_64.multiplied s .r10 s.regs.r10 s.regs.r8 4
  | 91 => plus s .r10 s.regs.r10 s.regs.rsi 3
  | 92 => load s .r11 s.regs.r10 3
  | 93 =>
    let v := s.regs.r11 ||| 4
    let next := s.undefBit.2.setFlags (Flags.logic .q v s.undefBit.1 s.flags)
    (next.setReg .q .r11 v).setRip (s.rip+4)
  | 94 => store s s.regs.r10 s.regs.r11 3
  | 95 => plus s .rax s.regs.rax 1 4
  | 96 => s.setRip (s.rip + 2 + (-32))
  | 97 => zero s .rax 2
  | 98 => plus s .rsp s.regs.rsp 88 4
  | _ => (s.setReg .q .rsp (p + 8)).setRip (s.mem.readSize .q p)

@[simp] theorem fin0 : (0 : Fin 100).val = 0 := rfl
@[simp] theorem fin1 : (1 : Fin 100).val = 1 := rfl
@[simp] theorem fin2 : (2 : Fin 100).val = 2 := rfl
@[simp] theorem fin3 : (3 : Fin 100).val = 3 := rfl
@[simp] theorem fin4 : (4 : Fin 100).val = 4 := rfl
@[simp] theorem fin5 : (5 : Fin 100).val = 5 := rfl
@[simp] theorem fin6 : (6 : Fin 100).val = 6 := rfl
@[simp] theorem fin7 : (7 : Fin 100).val = 7 := rfl
@[simp] theorem fin8 : (8 : Fin 100).val = 8 := rfl
@[simp] theorem fin9 : (9 : Fin 100).val = 9 := rfl
@[simp] theorem fin10 : (10 : Fin 100).val = 10 := rfl
@[simp] theorem fin11 : (11 : Fin 100).val = 11 := rfl
@[simp] theorem fin12 : (12 : Fin 100).val = 12 := rfl
@[simp] theorem fin13 : (13 : Fin 100).val = 13 := rfl
@[simp] theorem fin14 : (14 : Fin 100).val = 14 := rfl
@[simp] theorem fin15 : (15 : Fin 100).val = 15 := rfl
@[simp] theorem fin16 : (16 : Fin 100).val = 16 := rfl
@[simp] theorem fin17 : (17 : Fin 100).val = 17 := rfl
@[simp] theorem fin18 : (18 : Fin 100).val = 18 := rfl
@[simp] theorem fin19 : (19 : Fin 100).val = 19 := rfl
@[simp] theorem fin20 : (20 : Fin 100).val = 20 := rfl
@[simp] theorem fin21 : (21 : Fin 100).val = 21 := rfl
@[simp] theorem fin22 : (22 : Fin 100).val = 22 := rfl
@[simp] theorem fin23 : (23 : Fin 100).val = 23 := rfl
@[simp] theorem fin24 : (24 : Fin 100).val = 24 := rfl
@[simp] theorem fin25 : (25 : Fin 100).val = 25 := rfl
@[simp] theorem fin26 : (26 : Fin 100).val = 26 := rfl
@[simp] theorem fin27 : (27 : Fin 100).val = 27 := rfl
@[simp] theorem fin28 : (28 : Fin 100).val = 28 := rfl
@[simp] theorem fin29 : (29 : Fin 100).val = 29 := rfl
@[simp] theorem fin30 : (30 : Fin 100).val = 30 := rfl
@[simp] theorem fin31 : (31 : Fin 100).val = 31 := rfl
@[simp] theorem fin32 : (32 : Fin 100).val = 32 := rfl
@[simp] theorem fin33 : (33 : Fin 100).val = 33 := rfl
@[simp] theorem fin34 : (34 : Fin 100).val = 34 := rfl
@[simp] theorem fin35 : (35 : Fin 100).val = 35 := rfl
@[simp] theorem fin36 : (36 : Fin 100).val = 36 := rfl
@[simp] theorem fin37 : (37 : Fin 100).val = 37 := rfl
@[simp] theorem fin38 : (38 : Fin 100).val = 38 := rfl
@[simp] theorem fin39 : (39 : Fin 100).val = 39 := rfl
@[simp] theorem fin40 : (40 : Fin 100).val = 40 := rfl
@[simp] theorem fin41 : (41 : Fin 100).val = 41 := rfl
@[simp] theorem fin42 : (42 : Fin 100).val = 42 := rfl
@[simp] theorem fin43 : (43 : Fin 100).val = 43 := rfl
@[simp] theorem fin44 : (44 : Fin 100).val = 44 := rfl
@[simp] theorem fin45 : (45 : Fin 100).val = 45 := rfl
@[simp] theorem fin46 : (46 : Fin 100).val = 46 := rfl
@[simp] theorem fin47 : (47 : Fin 100).val = 47 := rfl
@[simp] theorem fin48 : (48 : Fin 100).val = 48 := rfl
@[simp] theorem fin49 : (49 : Fin 100).val = 49 := rfl
@[simp] theorem fin50 : (50 : Fin 100).val = 50 := rfl
@[simp] theorem fin51 : (51 : Fin 100).val = 51 := rfl
@[simp] theorem fin52 : (52 : Fin 100).val = 52 := rfl
@[simp] theorem fin53 : (53 : Fin 100).val = 53 := rfl
@[simp] theorem fin54 : (54 : Fin 100).val = 54 := rfl
@[simp] theorem fin55 : (55 : Fin 100).val = 55 := rfl
@[simp] theorem fin56 : (56 : Fin 100).val = 56 := rfl
@[simp] theorem fin57 : (57 : Fin 100).val = 57 := rfl
@[simp] theorem fin58 : (58 : Fin 100).val = 58 := rfl
@[simp] theorem fin59 : (59 : Fin 100).val = 59 := rfl
@[simp] theorem fin60 : (60 : Fin 100).val = 60 := rfl
@[simp] theorem fin61 : (61 : Fin 100).val = 61 := rfl
@[simp] theorem fin62 : (62 : Fin 100).val = 62 := rfl
@[simp] theorem fin63 : (63 : Fin 100).val = 63 := rfl
@[simp] theorem fin64 : (64 : Fin 100).val = 64 := rfl
@[simp] theorem fin65 : (65 : Fin 100).val = 65 := rfl
@[simp] theorem fin66 : (66 : Fin 100).val = 66 := rfl
@[simp] theorem fin67 : (67 : Fin 100).val = 67 := rfl
@[simp] theorem fin68 : (68 : Fin 100).val = 68 := rfl
@[simp] theorem fin69 : (69 : Fin 100).val = 69 := rfl
@[simp] theorem fin70 : (70 : Fin 100).val = 70 := rfl
@[simp] theorem fin71 : (71 : Fin 100).val = 71 := rfl
@[simp] theorem fin72 : (72 : Fin 100).val = 72 := rfl
@[simp] theorem fin73 : (73 : Fin 100).val = 73 := rfl
@[simp] theorem fin74 : (74 : Fin 100).val = 74 := rfl
@[simp] theorem fin75 : (75 : Fin 100).val = 75 := rfl
@[simp] theorem fin76 : (76 : Fin 100).val = 76 := rfl
@[simp] theorem fin77 : (77 : Fin 100).val = 77 := rfl
@[simp] theorem fin78 : (78 : Fin 100).val = 78 := rfl
@[simp] theorem fin79 : (79 : Fin 100).val = 79 := rfl
@[simp] theorem fin80 : (80 : Fin 100).val = 80 := rfl
@[simp] theorem fin81 : (81 : Fin 100).val = 81 := rfl
@[simp] theorem fin82 : (82 : Fin 100).val = 82 := rfl
@[simp] theorem fin83 : (83 : Fin 100).val = 83 := rfl
@[simp] theorem fin84 : (84 : Fin 100).val = 84 := rfl
@[simp] theorem fin85 : (85 : Fin 100).val = 85 := rfl
@[simp] theorem fin86 : (86 : Fin 100).val = 86 := rfl
@[simp] theorem fin87 : (87 : Fin 100).val = 87 := rfl
@[simp] theorem fin88 : (88 : Fin 100).val = 88 := rfl
@[simp] theorem fin89 : (89 : Fin 100).val = 89 := rfl
@[simp] theorem fin90 : (90 : Fin 100).val = 90 := rfl
@[simp] theorem fin91 : (91 : Fin 100).val = 91 := rfl
@[simp] theorem fin92 : (92 : Fin 100).val = 92 := rfl
@[simp] theorem fin93 : (93 : Fin 100).val = 93 := rfl
@[simp] theorem fin94 : (94 : Fin 100).val = 94 := rfl
@[simp] theorem fin95 : (95 : Fin 100).val = 95 := rfl
@[simp] theorem fin96 : (96 : Fin 100).val = 96 := rfl
@[simp] theorem fin97 : (97 : Fin 100).val = 97 := rfl
@[simp] theorem fin98 : (98 : Fin 100).val = 98 := rfl
@[simp] theorem fin99 : (99 : Fin 100).val = 99 := rfl

theorem wordMask (v : Val) : v &&& 0xffffffffffffffff#64 = v := BitVec.and_allOnes

macro "check_fanout_maintain_step" : tactic =>
  `(tactic| simp [step, Cpu.stopped, *, Op.lockIllegal, Operand.locked,
      show imulrEncodable .q = true by decide, wellFormed2, Operand.isMem, Cpu.readOperand,
      Cpu.writeOperand, Cpu.getReg, Cpu.readMem, Ea.addr, Ea.offset, Regs.get,
      effect,plus,zero,shiftRight,shiftLeft, VarintPut.X86_64.write_byte, callEffect, Cpu.push, load, store, Flags.shiftCount, Flags.addResult, Flags.subResult,
      BitVec.zero_sub, BitVec.and_self, Value.sar, Value.trunc, Size.mask, BitVec.and_allOnes, wordMask,
      Value.signExt, BitVec.signExtend_eq, Cpu.writeMem, Scale.toVal, Flags.inc, Flags.dec,
      ShellSize.X86_64.imul_low, ShellSize.X86_64.multiplied, BitVec.add_assoc])

end Libp2p.FanoutMaintain.X86_64
