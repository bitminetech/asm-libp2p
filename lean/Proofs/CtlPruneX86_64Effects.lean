import Proofs.MsPutX86_64Steps
import Proofs.OnStreamCloseX86_64Steps
import Proofs.VarintPutX86_64
import Models.CtlPruneX86_64
import Proofs.ShellSizeX86_64Steps
import Proofs.ShellAddressX86_64Steps

namespace Libp2p.CtlPrune.X86_64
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

def effect (i : Fin 103) (s : Cpu) : Cpu :=
  let p := s.regs.rsp
  match i.val with
  | 0 => ((s.setFlags (Flags.sub .q s.regs.rsp 136 s.flags)).setReg .q .rsp (s.regs.rsp-136)).setRip (s.rip+7)
  | 1 => store s (s.regs.rsp+16) s.regs.rsi 5
  | 2 => store s (s.regs.rsp+24) s.regs.rdx 5
  | 3 => store s (s.regs.rsp+32) s.regs.rcx 5
  | 4 => plus s .rdi s.regs.rdi (s.mem.readSize .q s.regs.rsi) 3
  | 5 => store s (s.regs.rsp+40) s.regs.rdi 5
  | 6 => load s .r8 (s.regs.rsi+8) 4
  | 7 => store s (s.regs.rsp+48) s.regs.r8 5
  | 8 => store s (s.regs.rsp+56) 0 9
  | 9 => store s (s.regs.rsp+64) 18446744073709551615 9
  | 10 => load s .r8 (s.regs.rsi+24) 4
  | 11 => store s (s.regs.rsp+72) s.regs.r8 5
  | 12 => load s .rdi (s.regs.rsp+40) 5
  | 13 => load s .r8 (s.regs.rsp+48) 5
  | 14 => (s.setReg .q .r9 s.regs.rdi).setRip (s.rip+3)
  | 15 =>
    let v := s.regs.rdi &&& 18446744073709551608
    let next := s.undefBit.2.setFlags (Flags.logic .q v s.undefBit.1 s.flags)
    (next.setReg .q .rdi v).setRip (s.rip+4)
  | 16 =>
    let v := s.regs.r9 &&& 7
    let next := s.undefBit.2.setFlags (Flags.logic .q v s.undefBit.1 s.flags)
    (next.setReg .q .r9 v).setRip (s.rip+4)
  | 17 => store s (s.regs.rsp+80) s.regs.r9 5
  | 18 => store s (s.regs.rsp+88) s.regs.r8 5
  | 19 => (s.setReg .q .rsi (s.regs.rsp+80)).setRip (s.rip+5)
  | 20 => callEffect (-56091) s
  | 21 => load s .rax (s.regs.rsp+80) 5
  | 22 => (s.setFlags (Flags.sub .q s.regs.rax 1 s.flags)).setRip (s.rip+4)
  | 23 => if Cc.ne.eval s.flags then s.setRip (s.rip + 6 + 138) else s.setRip (s.rip+6)
  | 24 => load s .rdi (s.regs.rsp+40) 5
  | 25 => load s .r8 (s.regs.rsp+48) 5
  | 26 => load s .r9 (s.regs.rsp+120) 5
  | 27 => (s.setReg .q .r10 (s.regs.rdi+s.regs.r9)).setRip (s.rip+4)
  | 28 => store s (s.regs.rsp+40) s.regs.r10 5
  | 29 => ((s.setFlags (Flags.sub .q s.regs.r8 s.regs.r9 s.flags)).setReg .q .r8 (s.regs.r8-s.regs.r9)).setRip (s.rip+3)
  | 30 => store s (s.regs.rsp+48) s.regs.r8 5
  | 31 => load s .r8 (s.regs.rsp+88) 5
  | 32 => load s .r9 (s.regs.rsp+96) 5
  | 33 => load s .r10 (s.regs.rsp+104) 5
  | 34 => (s.setFlags (Flags.sub .q s.regs.r8 1 s.flags)).setRip (s.rip+4)
  | 35 => if Cc.ne.eval s.flags then s.setRip (s.rip + 2 + 29) else s.setRip (s.rip+2)
  | 36 => (s.setFlags (Flags.sub .q s.regs.r9 2 s.flags)).setRip (s.rip+4)
  | 37 => if Cc.ne.eval s.flags then s.setRip (s.rip + 2 + (-115)) else s.setRip (s.rip+2)
  | 38 => plus s .r10 s.regs.r10 s.regs.rdi 3
  | 39 => store s (s.regs.rsp+56) s.regs.r10 5
  | 40 => load s .r10 (s.regs.rsp+112) 5
  | 41 => store s (s.regs.rsp+64) s.regs.r10 5
  | 42 => s.setRip (s.rip + 5 + (-138))
  | 43 => (s.setFlags (Flags.sub .q s.regs.r8 3 s.flags)).setRip (s.rip+4)
  | 44 => if Cc.ne.eval s.flags then s.setRip (s.rip + 6 + (-148)) else s.setRip (s.rip+6)
  | 45 =>
    let v := s.regs.r9
    let next := s.undefBit.2.setFlags (Flags.logic .q v s.undefBit.1 s.flags)
    next.setRip (s.rip+3)
  | 46 => if Cc.ne.eval s.flags then s.setRip (s.rip + 6 + (-157)) else s.setRip (s.rip+6)
  | 47 => (s.setFlags (Flags.sub .q s.regs.r10 86400 s.flags)).setRip (s.rip+7)
  | 48 => if Cc.b.eval s.flags then s.setRip (s.rip + 2 + 7) else s.setRip (s.rip+2)
  | 49 => (s.setReg .q .r10 86400).setRip (s.rip+7)
  | 50 => (s.setReg .q .r9 1000).setRip (s.rip+7)
  | 51 => ShellSize.X86_64.multiplied s .r10 s.regs.r10 s.regs.r9 4
  | 52 => store s (s.regs.rsp+72) s.regs.r10 5
  | 53 => s.setRip (s.rip + 5 + (-194))
  | 54 => load s .r8 (s.regs.rsp+64) 5
  | 55 => (s.setFlags (Flags.sub .q s.regs.r8 257 s.flags)).setRip (s.rip+7)
  | 56 => if Cc.ae.eval s.flags then s.setRip (s.rip + 6 + 163) else s.setRip (s.rip+6)
  | 57 => load s .r9 (s.regs.rsp+56) 5
  | 58 => load s .r10 (s.regs.rsp+16) 5
  | 59 => load s .r10 (s.regs.r10+16) 4
  | 60 => load s .rsi (s.regs.rsp+24) 5
  | 61 => load s .rdi (s.regs.rsp+32) 5
  | 62 =>
    let v := s.regs.r10
    let next := s.undefBit.2.setFlags (Flags.logic .q v s.undefBit.1 s.flags)
    next.setRip (s.rip+3)
  | 63 => if Cc.e.eval s.flags then s.setRip (s.rip + 6 + 130) else s.setRip (s.rip+6)
  | 64 => load s .rax s.regs.rsi 3
  | 65 =>
    let v := s.regs.rax
    let next := s.undefBit.2.setFlags (Flags.logic .q v s.undefBit.1 s.flags)
    next.setRip (s.rip+3)
  | 66 => if Cc.e.eval s.flags then s.setRip (s.rip + 2 + 41) else s.setRip (s.rip+2)
  | 67 => load s .rax (s.regs.rsi+16) 4
  | 68 => (s.setFlags (Flags.sub .q s.regs.rax s.regs.r8 s.flags)).setRip (s.rip+3)
  | 69 => if Cc.ne.eval s.flags then s.setRip (s.rip + 2 + 32) else s.setRip (s.rip+2)
  | 70 => (s.setReg .q .rdx (s.regs.rsi+32)).setRip (s.rip+4)
  | 71 => zero s .rcx 2
  | 72 => (s.setFlags (Flags.sub .q s.regs.rcx s.regs.r8 s.flags)).setRip (s.rip+3)
  | 73 => if Cc.e.eval s.flags then s.setRip (s.rip + 2 + 38) else s.setRip (s.rip+2)
  | 74 => (s.setReg .d .rax (Value.zext .b (s.mem.readSize .b (s.regs.r9+s.regs.rcx)))).setRip (s.rip+5)
  | 75 => (s.setReg .d .r11 (Value.zext .b (s.mem.readSize .b (s.regs.rdx+s.regs.rcx)))).setRip (s.rip+5)
  | 76 => (s.setFlags (Flags.sub .q s.regs.rax s.regs.r11 s.flags)).setRip (s.rip+3)
  | 77 => if Cc.ne.eval s.flags then s.setRip (s.rip + 2 + 6) else s.setRip (s.rip+2)
  | 78 => plus s .rcx s.regs.rcx 1 4
  | 79 => s.setRip (s.rip + 2 + (-26))
  | 80 => plus s .rdi s.regs.rdi 64 4
  | 81 => plus s .rsi s.regs.rsi 456 7
  | 82 => ((s.setFlags (Flags.sub .q s.regs.r10 1 s.flags)).setReg .q .r10 (s.regs.r10-1)).setRip (s.rip+4)
  | 83 => s.setRip (s.rip + 2 + (-75))
  | 84 => store s (s.regs.rsp+32) s.regs.rdi 5
  | 85 => load s .rax s.regs.rdi 3
  | 86 =>
    let v := s.regs.rax &&& 2
    let next := s.undefBit.2.setFlags (Flags.logic .q v s.undefBit.1 s.flags)
    (next.setReg .q .rax v).setRip (s.rip+4)
  | 87 => if Cc.e.eval s.flags then s.setRip (s.rip + 2 + 18) else s.setRip (s.rip+2)
  | 88 => load s .rdx (s.regs.rsp+16) 5
  | 89 => plus s .rdx s.regs.rdx 32 4
  | 90 => (s.setReg .q .rcx (s.regs.rdx+8)).setRip (s.rip+4)
  | 91 => callEffect (-76729) s
  | 92 => load s .rdi (s.regs.rsp+32) 5
  | 93 => load s .rsi (s.regs.rsp+16) 5
  | 94 => load s .rsi (s.regs.rsi+32) 4
  | 95 => plus s .rsi s.regs.rsi (s.mem.readSize .q (s.regs.rsp+72)) 5
  | 96 => load s .rdx (s.regs.rdi+16) 4
  | 97 => (s.setFlags (Flags.sub .q s.regs.rdx s.regs.rsi s.flags)).setRip (s.rip+3)
  | 98 => if Cc.ae.eval s.flags then s.setRip (s.rip + 2 + 4) else s.setRip (s.rip+2)
  | 99 => store s (s.regs.rdi+16) s.regs.rsi 4
  | 100 => zero s .rax 2
  | 101 => plus s .rsp s.regs.rsp 136 7
  | _ => (s.setReg .q .rsp (p + 8)).setRip (s.mem.readSize .q p)

@[simp] theorem fin0 : (0 : Fin 103).val = 0 := rfl
@[simp] theorem fin1 : (1 : Fin 103).val = 1 := rfl
@[simp] theorem fin2 : (2 : Fin 103).val = 2 := rfl
@[simp] theorem fin3 : (3 : Fin 103).val = 3 := rfl
@[simp] theorem fin4 : (4 : Fin 103).val = 4 := rfl
@[simp] theorem fin5 : (5 : Fin 103).val = 5 := rfl
@[simp] theorem fin6 : (6 : Fin 103).val = 6 := rfl
@[simp] theorem fin7 : (7 : Fin 103).val = 7 := rfl
@[simp] theorem fin8 : (8 : Fin 103).val = 8 := rfl
@[simp] theorem fin9 : (9 : Fin 103).val = 9 := rfl
@[simp] theorem fin10 : (10 : Fin 103).val = 10 := rfl
@[simp] theorem fin11 : (11 : Fin 103).val = 11 := rfl
@[simp] theorem fin12 : (12 : Fin 103).val = 12 := rfl
@[simp] theorem fin13 : (13 : Fin 103).val = 13 := rfl
@[simp] theorem fin14 : (14 : Fin 103).val = 14 := rfl
@[simp] theorem fin15 : (15 : Fin 103).val = 15 := rfl
@[simp] theorem fin16 : (16 : Fin 103).val = 16 := rfl
@[simp] theorem fin17 : (17 : Fin 103).val = 17 := rfl
@[simp] theorem fin18 : (18 : Fin 103).val = 18 := rfl
@[simp] theorem fin19 : (19 : Fin 103).val = 19 := rfl
@[simp] theorem fin20 : (20 : Fin 103).val = 20 := rfl
@[simp] theorem fin21 : (21 : Fin 103).val = 21 := rfl
@[simp] theorem fin22 : (22 : Fin 103).val = 22 := rfl
@[simp] theorem fin23 : (23 : Fin 103).val = 23 := rfl
@[simp] theorem fin24 : (24 : Fin 103).val = 24 := rfl
@[simp] theorem fin25 : (25 : Fin 103).val = 25 := rfl
@[simp] theorem fin26 : (26 : Fin 103).val = 26 := rfl
@[simp] theorem fin27 : (27 : Fin 103).val = 27 := rfl
@[simp] theorem fin28 : (28 : Fin 103).val = 28 := rfl
@[simp] theorem fin29 : (29 : Fin 103).val = 29 := rfl
@[simp] theorem fin30 : (30 : Fin 103).val = 30 := rfl
@[simp] theorem fin31 : (31 : Fin 103).val = 31 := rfl
@[simp] theorem fin32 : (32 : Fin 103).val = 32 := rfl
@[simp] theorem fin33 : (33 : Fin 103).val = 33 := rfl
@[simp] theorem fin34 : (34 : Fin 103).val = 34 := rfl
@[simp] theorem fin35 : (35 : Fin 103).val = 35 := rfl
@[simp] theorem fin36 : (36 : Fin 103).val = 36 := rfl
@[simp] theorem fin37 : (37 : Fin 103).val = 37 := rfl
@[simp] theorem fin38 : (38 : Fin 103).val = 38 := rfl
@[simp] theorem fin39 : (39 : Fin 103).val = 39 := rfl
@[simp] theorem fin40 : (40 : Fin 103).val = 40 := rfl
@[simp] theorem fin41 : (41 : Fin 103).val = 41 := rfl
@[simp] theorem fin42 : (42 : Fin 103).val = 42 := rfl
@[simp] theorem fin43 : (43 : Fin 103).val = 43 := rfl
@[simp] theorem fin44 : (44 : Fin 103).val = 44 := rfl
@[simp] theorem fin45 : (45 : Fin 103).val = 45 := rfl
@[simp] theorem fin46 : (46 : Fin 103).val = 46 := rfl
@[simp] theorem fin47 : (47 : Fin 103).val = 47 := rfl
@[simp] theorem fin48 : (48 : Fin 103).val = 48 := rfl
@[simp] theorem fin49 : (49 : Fin 103).val = 49 := rfl
@[simp] theorem fin50 : (50 : Fin 103).val = 50 := rfl
@[simp] theorem fin51 : (51 : Fin 103).val = 51 := rfl
@[simp] theorem fin52 : (52 : Fin 103).val = 52 := rfl
@[simp] theorem fin53 : (53 : Fin 103).val = 53 := rfl
@[simp] theorem fin54 : (54 : Fin 103).val = 54 := rfl
@[simp] theorem fin55 : (55 : Fin 103).val = 55 := rfl
@[simp] theorem fin56 : (56 : Fin 103).val = 56 := rfl
@[simp] theorem fin57 : (57 : Fin 103).val = 57 := rfl
@[simp] theorem fin58 : (58 : Fin 103).val = 58 := rfl
@[simp] theorem fin59 : (59 : Fin 103).val = 59 := rfl
@[simp] theorem fin60 : (60 : Fin 103).val = 60 := rfl
@[simp] theorem fin61 : (61 : Fin 103).val = 61 := rfl
@[simp] theorem fin62 : (62 : Fin 103).val = 62 := rfl
@[simp] theorem fin63 : (63 : Fin 103).val = 63 := rfl
@[simp] theorem fin64 : (64 : Fin 103).val = 64 := rfl
@[simp] theorem fin65 : (65 : Fin 103).val = 65 := rfl
@[simp] theorem fin66 : (66 : Fin 103).val = 66 := rfl
@[simp] theorem fin67 : (67 : Fin 103).val = 67 := rfl
@[simp] theorem fin68 : (68 : Fin 103).val = 68 := rfl
@[simp] theorem fin69 : (69 : Fin 103).val = 69 := rfl
@[simp] theorem fin70 : (70 : Fin 103).val = 70 := rfl
@[simp] theorem fin71 : (71 : Fin 103).val = 71 := rfl
@[simp] theorem fin72 : (72 : Fin 103).val = 72 := rfl
@[simp] theorem fin73 : (73 : Fin 103).val = 73 := rfl
@[simp] theorem fin74 : (74 : Fin 103).val = 74 := rfl
@[simp] theorem fin75 : (75 : Fin 103).val = 75 := rfl
@[simp] theorem fin76 : (76 : Fin 103).val = 76 := rfl
@[simp] theorem fin77 : (77 : Fin 103).val = 77 := rfl
@[simp] theorem fin78 : (78 : Fin 103).val = 78 := rfl
@[simp] theorem fin79 : (79 : Fin 103).val = 79 := rfl
@[simp] theorem fin80 : (80 : Fin 103).val = 80 := rfl
@[simp] theorem fin81 : (81 : Fin 103).val = 81 := rfl
@[simp] theorem fin82 : (82 : Fin 103).val = 82 := rfl
@[simp] theorem fin83 : (83 : Fin 103).val = 83 := rfl
@[simp] theorem fin84 : (84 : Fin 103).val = 84 := rfl
@[simp] theorem fin85 : (85 : Fin 103).val = 85 := rfl
@[simp] theorem fin86 : (86 : Fin 103).val = 86 := rfl
@[simp] theorem fin87 : (87 : Fin 103).val = 87 := rfl
@[simp] theorem fin88 : (88 : Fin 103).val = 88 := rfl
@[simp] theorem fin89 : (89 : Fin 103).val = 89 := rfl
@[simp] theorem fin90 : (90 : Fin 103).val = 90 := rfl
@[simp] theorem fin91 : (91 : Fin 103).val = 91 := rfl
@[simp] theorem fin92 : (92 : Fin 103).val = 92 := rfl
@[simp] theorem fin93 : (93 : Fin 103).val = 93 := rfl
@[simp] theorem fin94 : (94 : Fin 103).val = 94 := rfl
@[simp] theorem fin95 : (95 : Fin 103).val = 95 := rfl
@[simp] theorem fin96 : (96 : Fin 103).val = 96 := rfl
@[simp] theorem fin97 : (97 : Fin 103).val = 97 := rfl
@[simp] theorem fin98 : (98 : Fin 103).val = 98 := rfl
@[simp] theorem fin99 : (99 : Fin 103).val = 99 := rfl
@[simp] theorem fin100 : (100 : Fin 103).val = 100 := rfl
@[simp] theorem fin101 : (101 : Fin 103).val = 101 := rfl
@[simp] theorem fin102 : (102 : Fin 103).val = 102 := rfl

theorem wordMask (v : Val) : v &&& 0xffffffffffffffff#64 = v := BitVec.and_allOnes

macro "check_ctl_prune_step" : tactic =>
  `(tactic| simp [step, Cpu.stopped, *, Op.lockIllegal, Operand.locked,
      show imulrEncodable .q = true by decide, wellFormed2, Operand.isMem, Cpu.readOperand,
      Cpu.writeOperand, Cpu.getReg, Cpu.readMem, Ea.addr, Ea.offset, Regs.get,
      effect,plus,zero,shiftRight,shiftLeft, VarintPut.X86_64.write_byte, callEffect, Cpu.push, load, store, Flags.shiftCount, Flags.addResult, Flags.subResult,
      BitVec.zero_sub, BitVec.and_self, Value.sar, Value.trunc, Size.mask, BitVec.and_allOnes, wordMask,
      Value.signExt, BitVec.signExtend_eq, Cpu.writeMem, Scale.toVal, Flags.inc, Flags.dec,
      ShellSize.X86_64.imul_low, ShellSize.X86_64.multiplied, BitVec.add_assoc])

end Libp2p.CtlPrune.X86_64
