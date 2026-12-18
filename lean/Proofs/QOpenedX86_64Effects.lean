import Proofs.HandleX86_64Steps
import Proofs.OnStreamCloseX86_64Steps
import Proofs.VarintPutX86_64
import Models.QOpenedX86_64
import Proofs.ShellSizeX86_64Steps
import Proofs.ShellAddressX86_64Steps

namespace Libp2p.QOpened.X86_64
open X86
open ShellSize.X86_64 (imul_low multiplied)
open Handle.X86_64 (shift)
open Slot.X86_64 (advanced)
set_option linter.unusedSimpArgs false

open OnStreamClose.X86_64 (cmp branch zero)

def load (s : Cpu) (d : GPR) (p n : Val) : Cpu :=
  (s.setReg .q d (s.mem.readSize .q p)).setRip (s.rip + n)

def store (s : Cpu) (p v n : Val) : Cpu :=
  ({s with mem := s.mem.writeSize .q p v} : Cpu).setRip (s.rip + n)

def callEffect (callDelta : Val) (s : Cpu) : Cpu :=
  ({ s.setReg .q .rsp (s.regs.rsp - 8) with
    mem := s.mem.writeSize .q (s.regs.rsp - 8) (s.rip + 5) } : Cpu).setRip
    (s.rip + 5 + callDelta)

@[simp] theorem fin0 : (0 : Fin 88).val = 0 := rfl
@[simp] theorem fin1 : (1 : Fin 88).val = 1 := rfl
@[simp] theorem fin2 : (2 : Fin 88).val = 2 := rfl
@[simp] theorem fin3 : (3 : Fin 88).val = 3 := rfl
@[simp] theorem fin4 : (4 : Fin 88).val = 4 := rfl
@[simp] theorem fin5 : (5 : Fin 88).val = 5 := rfl
@[simp] theorem fin6 : (6 : Fin 88).val = 6 := rfl
@[simp] theorem fin7 : (7 : Fin 88).val = 7 := rfl
@[simp] theorem fin8 : (8 : Fin 88).val = 8 := rfl
@[simp] theorem fin9 : (9 : Fin 88).val = 9 := rfl
@[simp] theorem fin10 : (10 : Fin 88).val = 10 := rfl
@[simp] theorem fin11 : (11 : Fin 88).val = 11 := rfl
@[simp] theorem fin12 : (12 : Fin 88).val = 12 := rfl
@[simp] theorem fin13 : (13 : Fin 88).val = 13 := rfl
@[simp] theorem fin14 : (14 : Fin 88).val = 14 := rfl
@[simp] theorem fin15 : (15 : Fin 88).val = 15 := rfl
@[simp] theorem fin16 : (16 : Fin 88).val = 16 := rfl
@[simp] theorem fin17 : (17 : Fin 88).val = 17 := rfl
@[simp] theorem fin18 : (18 : Fin 88).val = 18 := rfl
@[simp] theorem fin19 : (19 : Fin 88).val = 19 := rfl
@[simp] theorem fin20 : (20 : Fin 88).val = 20 := rfl
@[simp] theorem fin21 : (21 : Fin 88).val = 21 := rfl
@[simp] theorem fin22 : (22 : Fin 88).val = 22 := rfl
@[simp] theorem fin23 : (23 : Fin 88).val = 23 := rfl
@[simp] theorem fin24 : (24 : Fin 88).val = 24 := rfl
@[simp] theorem fin25 : (25 : Fin 88).val = 25 := rfl
@[simp] theorem fin26 : (26 : Fin 88).val = 26 := rfl
@[simp] theorem fin27 : (27 : Fin 88).val = 27 := rfl
@[simp] theorem fin28 : (28 : Fin 88).val = 28 := rfl
@[simp] theorem fin29 : (29 : Fin 88).val = 29 := rfl
@[simp] theorem fin30 : (30 : Fin 88).val = 30 := rfl
@[simp] theorem fin31 : (31 : Fin 88).val = 31 := rfl
@[simp] theorem fin32 : (32 : Fin 88).val = 32 := rfl
@[simp] theorem fin33 : (33 : Fin 88).val = 33 := rfl
@[simp] theorem fin34 : (34 : Fin 88).val = 34 := rfl
@[simp] theorem fin35 : (35 : Fin 88).val = 35 := rfl
@[simp] theorem fin36 : (36 : Fin 88).val = 36 := rfl
@[simp] theorem fin37 : (37 : Fin 88).val = 37 := rfl
@[simp] theorem fin38 : (38 : Fin 88).val = 38 := rfl
@[simp] theorem fin39 : (39 : Fin 88).val = 39 := rfl
@[simp] theorem fin40 : (40 : Fin 88).val = 40 := rfl
@[simp] theorem fin41 : (41 : Fin 88).val = 41 := rfl
@[simp] theorem fin42 : (42 : Fin 88).val = 42 := rfl
@[simp] theorem fin43 : (43 : Fin 88).val = 43 := rfl
@[simp] theorem fin44 : (44 : Fin 88).val = 44 := rfl
@[simp] theorem fin45 : (45 : Fin 88).val = 45 := rfl
@[simp] theorem fin46 : (46 : Fin 88).val = 46 := rfl
@[simp] theorem fin47 : (47 : Fin 88).val = 47 := rfl
@[simp] theorem fin48 : (48 : Fin 88).val = 48 := rfl
@[simp] theorem fin49 : (49 : Fin 88).val = 49 := rfl
@[simp] theorem fin50 : (50 : Fin 88).val = 50 := rfl
@[simp] theorem fin51 : (51 : Fin 88).val = 51 := rfl
@[simp] theorem fin52 : (52 : Fin 88).val = 52 := rfl
@[simp] theorem fin53 : (53 : Fin 88).val = 53 := rfl
@[simp] theorem fin54 : (54 : Fin 88).val = 54 := rfl
@[simp] theorem fin55 : (55 : Fin 88).val = 55 := rfl
@[simp] theorem fin56 : (56 : Fin 88).val = 56 := rfl
@[simp] theorem fin57 : (57 : Fin 88).val = 57 := rfl
@[simp] theorem fin58 : (58 : Fin 88).val = 58 := rfl
@[simp] theorem fin59 : (59 : Fin 88).val = 59 := rfl
@[simp] theorem fin60 : (60 : Fin 88).val = 60 := rfl
@[simp] theorem fin61 : (61 : Fin 88).val = 61 := rfl
@[simp] theorem fin62 : (62 : Fin 88).val = 62 := rfl
@[simp] theorem fin63 : (63 : Fin 88).val = 63 := rfl
@[simp] theorem fin64 : (64 : Fin 88).val = 64 := rfl
@[simp] theorem fin65 : (65 : Fin 88).val = 65 := rfl
@[simp] theorem fin66 : (66 : Fin 88).val = 66 := rfl
@[simp] theorem fin67 : (67 : Fin 88).val = 67 := rfl
@[simp] theorem fin68 : (68 : Fin 88).val = 68 := rfl
@[simp] theorem fin69 : (69 : Fin 88).val = 69 := rfl
@[simp] theorem fin70 : (70 : Fin 88).val = 70 := rfl
@[simp] theorem fin71 : (71 : Fin 88).val = 71 := rfl
@[simp] theorem fin72 : (72 : Fin 88).val = 72 := rfl
@[simp] theorem fin73 : (73 : Fin 88).val = 73 := rfl
@[simp] theorem fin74 : (74 : Fin 88).val = 74 := rfl
@[simp] theorem fin75 : (75 : Fin 88).val = 75 := rfl
@[simp] theorem fin76 : (76 : Fin 88).val = 76 := rfl
@[simp] theorem fin77 : (77 : Fin 88).val = 77 := rfl
@[simp] theorem fin78 : (78 : Fin 88).val = 78 := rfl
@[simp] theorem fin79 : (79 : Fin 88).val = 79 := rfl
@[simp] theorem fin80 : (80 : Fin 88).val = 80 := rfl
@[simp] theorem fin81 : (81 : Fin 88).val = 81 := rfl
@[simp] theorem fin82 : (82 : Fin 88).val = 82 := rfl
@[simp] theorem fin83 : (83 : Fin 88).val = 83 := rfl
@[simp] theorem fin84 : (84 : Fin 88).val = 84 := rfl
@[simp] theorem fin85 : (85 : Fin 88).val = 85 := rfl
@[simp] theorem fin86 : (86 : Fin 88).val = 86 := rfl
@[simp] theorem fin87 : (87 : Fin 88).val = 87 := rfl

def effect (i : Fin 88) (s : Cpu) : Cpu :=
  match i.val with
  | 0 => ((s.setFlags (Flags.sub .q s.regs.rsp 152 s.flags)).setReg .q .rsp (s.regs.rsp-152)).setRip (s.rip+7)
  | 1 => (s.setReg .q .rcx s.regs.rdi).setRip (s.rip+3)
  | 2 => (s.setReg .q .rdi s.regs.rsi).setRip (s.rip+3)
  | 3 => (s.setReg .q .rsi s.regs.rcx).setRip (s.rip+3)
  | 4 => store s (s.regs.rsp+32) s.regs.rdi 5
  | 5 => store s (s.regs.rsp+40) s.regs.rsi 5
  | 6 => store s (s.regs.rsp+48) s.regs.rdx 5
  | 7 => load s .r8 (s.regs.rsi+16) 4
  | 8 => store s (s.regs.rsp+56) s.regs.r8 5
  | 9 => load s .rcx (s.regs.rsi+32) 4
  | 10 => (s.undefBit.2.setFlags (Flags.logic .q s.regs.rcx s.undefBit.1 s.flags)).setRip (s.rip+3)
  | 11 => if Cc.eval .e s.flags then s.setRipChecked (s.rip+6+174) else s.setRip (s.rip+6)
  | 12 => store s (s.regs.rsp+72) s.regs.rcx 5
  | 13 => (s.setReg .q .rsi (s.regs.rsp+72)).setRip (s.rip+5)
  | 14 => (s.setReg .q .rdx (s.regs.rsp+64)).setRip (s.rip+5)
  | 15 => callEffect (-81657) s
  | 16 => load s .r8 (s.regs.rsp+64) 5
  | 17 => (s.undefBit.2.setFlags (Flags.logic .q s.regs.r8 s.undefBit.1 s.flags)).setRip (s.rip+3)
  | 18 => if Cc.eval .e s.flags then s.setRipChecked (s.rip+6+239) else s.setRip (s.rip+6)
  | 19 => load s .rdi (s.regs.rsp+32) 5
  | 20 => ((s.setFlags (Flags.add .q s.regs.r8 s.regs.rdi s.flags)).setReg .q .r8 (s.regs.r8+s.regs.rdi)).setRip (s.rip+3)
  | 21 => load s .rcx (s.regs.r8+16) 4
  | 22 => (s.undefBit.2.setFlags (Flags.logic .q s.regs.rcx s.undefBit.1 s.flags)).setRip (s.rip+3)
  | 23 => if Cc.eval .ne s.flags then s.setRipChecked (s.rip+6+218) else s.setRip (s.rip+6)
  | 24 => load s .r9 (s.regs.r8+8) 4
  | 25 => (s.setReg .q .r10 1680).setRip (s.rip+7)
  | 26 => multiplied s .r9 s.regs.r9 s.regs.r10 4
  | 27 => load s .r8 (s.regs.rdi+1296) 7
  | 28 => ((s.setFlags (Flags.add .q s.regs.r8 s.regs.r9 s.flags)).setReg .q .r8 (s.regs.r8+s.regs.r9)).setRip (s.rip+3)
  | 29 => ((s.setFlags (Flags.add .q s.regs.r8 s.regs.rdi s.flags)).setReg .q .r8 (s.regs.r8+s.regs.rdi)).setRip (s.rip+3)
  | 30 => load s .r9 (s.regs.r8+8) 4
  | 31 => ((s.undefBit.2.setFlags (Flags.logic .q (s.regs.r9 &&& 1024) s.undefBit.1 s.flags)).setReg .q .r9 (s.regs.r9 &&& 1024)).setRip (s.rip+7)
  | 32 => (s.undefBit.2.setFlags (Flags.logic .q s.regs.r9 s.undefBit.1 s.flags)).setRip (s.rip+3)
  | 33 => if Cc.eval .e s.flags then s.setRipChecked (s.rip+6+170) else s.setRip (s.rip+6)
  | 34 => load s .r9 (s.regs.r8+1664) 7
  | 35 => load s .rsi (s.regs.rsp+40) 5
  | 36 => load s .r10 (s.regs.rsi+24) 4
  | 37 => (s.setFlags (Flags.sub .q s.regs.r9 s.regs.r10 s.flags)).setRip (s.rip+3)
  | 38 => if Cc.eval .ne s.flags then s.setRipChecked (s.rip+6+145) else s.setRip (s.rip+6)
  | 39 => load s .r8 (s.regs.rsp+56) 5
  | 40 => (s.undefBit.2.setFlags (Flags.logic .q s.regs.r8 s.undefBit.1 s.flags)).setRip (s.rip+3)
  | 41 => if Cc.eval .ne s.flags then s.setRipChecked (s.rip+6+168) else s.setRip (s.rip+6)
  | 42 => (s.setReg .q .rcx 4).setRip (s.rip+7)
  | 43 => store s (s.regs.rsp+80) s.regs.rcx 5
  | 44 => (s.setReg .q .rsi (s.regs.rsp+64)).setRip (s.rip+5)
  | 45 => load s .rdx (s.regs.rsp+48) 5
  | 46 => callEffect (-46862) s
  | 47 => s.setRipChecked (s.rip+5+(151))
  | 48 => ((s.setFlags (Flags.add .q s.regs.rsi 24 s.flags)).setReg .q .rsi (s.regs.rsi+24)).setRip (s.rip+4)
  | 49 => (s.setReg .q .rdx (s.regs.rsp+88)).setRip (s.rip+5)
  | 50 => callEffect (-1937) s
  | 51 => load s .r8 (s.regs.rsp+88) 5
  | 52 => (s.undefBit.2.setFlags (Flags.logic .q s.regs.r8 s.undefBit.1 s.flags)).setRip (s.rip+3)
  | 53 => if Cc.eval .e s.flags then s.setRipChecked (s.rip+2+75) else s.setRip (s.rip+2)
  | 54 => load s .rdi (s.regs.rsp+32) 5
  | 55 => ((s.setFlags (Flags.add .q s.regs.r8 s.regs.rdi s.flags)).setReg .q .r8 (s.regs.r8+s.regs.rdi)).setRip (s.rip+3)
  | 56 => load s .r9 (s.regs.r8) 3
  | 57 => shift s .shr .r9 32 (s.regs.r9 >>> (32 : Nat))
  | 58 => (s.setFlags (Flags.sub .q s.regs.r9 6 s.flags)).setRip (s.rip+4)
  | 59 => if Cc.eval .ne s.flags then s.setRipChecked (s.rip+2+54) else s.setRip (s.rip+2)
  | 60 => load s .r8 (s.regs.rsp+56) 5
  | 61 => (s.undefBit.2.setFlags (Flags.logic .q s.regs.r8 s.undefBit.1 s.flags)).setRip (s.rip+3)
  | 62 => if Cc.eval .e s.flags then s.setRipChecked (s.rip+2+96) else s.setRip (s.rip+2)
  | 63 => store s (s.regs.rsp+96) s.regs.r8 5
  | 64 => (s.setReg .q .rcx 0).setRip (s.rip+7)
  | 65 => store s (s.regs.rsp+104) s.regs.rcx 5
  | 66 => (s.setReg .q .rsi (s.regs.rsp+88)).setRip (s.rip+5)
  | 67 => (s.setReg .q .rdx (s.regs.rsp+64)).setRip (s.rip+5)
  | 68 => callEffect (-49834) s
  | 69 => load s .r8 (s.regs.rsp+64) 5
  | 70 => (s.undefBit.2.setFlags (Flags.logic .q s.regs.r8 s.undefBit.1 s.flags)).setRip (s.rip+3)
  | 71 => if Cc.eval .e s.flags then s.setRipChecked (s.rip+2+2) else s.setRip (s.rip+2)
  | 72 => s.setRipChecked (s.rip+2+(37))
  | 73 => load s .r8 (s.regs.rsp+56) 5
  | 74 => (s.undefBit.2.setFlags (Flags.logic .q s.regs.r8 s.undefBit.1 s.flags)).setRip (s.rip+3)
  | 75 => if Cc.eval .e s.flags then s.setRipChecked (s.rip+2+42) else s.setRip (s.rip+2)
  | 76 => load s .rdi (s.regs.rsp+32) 5
  | 77 => load s .r8 (s.regs.rdi+1504) 7
  | 78 => ((s.setFlags (Flags.add .q s.regs.rdi s.regs.r8 s.flags)).setReg .q .rdi (s.regs.rdi+s.regs.r8)).setRip (s.rip+3)
  | 79 => (s.setReg .q .rsi (s.regs.rsp+56)).setRip (s.rip+5)
  | 80 => callEffect (-2345) s
  | 81 => s.setRipChecked (s.rip+2+(15))
  | 82 => load s .rdi (s.regs.rsp+32) 5
  | 83 => (s.setReg .q .rsi (s.regs.rsp+56)).setRip (s.rip+5)
  | 84 => callEffect (-1834) s
  | 85 => (s.setReg .q .rax 0).setRip (s.rip+7)
  | 86 => ((s.setFlags (Flags.add .q s.regs.rsp 152 s.flags)).setReg .q .rsp (s.regs.rsp+152)).setRip (s.rip+7)
  | _ => (s.setReg .q .rsp (s.regs.rsp+8)).setRip (s.mem.readSize .q s.regs.rsp)

set_option maxRecDepth 1000000
set_option maxHeartbeats 1500000

end Libp2p.QOpened.X86_64
