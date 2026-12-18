import Proofs.HandleX86_64Steps
import Proofs.OnStreamCloseX86_64Steps
import Proofs.VarintPutX86_64
import Models.StreamOpenX86_64
import Proofs.ShellSizeX86_64Steps
import Proofs.ShellAddressX86_64Steps

namespace Libp2p.StreamOpen.X86_64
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

@[simp] theorem fin0 : (0 : Fin 113).val = 0 := rfl
@[simp] theorem fin1 : (1 : Fin 113).val = 1 := rfl
@[simp] theorem fin2 : (2 : Fin 113).val = 2 := rfl
@[simp] theorem fin3 : (3 : Fin 113).val = 3 := rfl
@[simp] theorem fin4 : (4 : Fin 113).val = 4 := rfl
@[simp] theorem fin5 : (5 : Fin 113).val = 5 := rfl
@[simp] theorem fin6 : (6 : Fin 113).val = 6 := rfl
@[simp] theorem fin7 : (7 : Fin 113).val = 7 := rfl
@[simp] theorem fin8 : (8 : Fin 113).val = 8 := rfl
@[simp] theorem fin9 : (9 : Fin 113).val = 9 := rfl
@[simp] theorem fin10 : (10 : Fin 113).val = 10 := rfl
@[simp] theorem fin11 : (11 : Fin 113).val = 11 := rfl
@[simp] theorem fin12 : (12 : Fin 113).val = 12 := rfl
@[simp] theorem fin13 : (13 : Fin 113).val = 13 := rfl
@[simp] theorem fin14 : (14 : Fin 113).val = 14 := rfl
@[simp] theorem fin15 : (15 : Fin 113).val = 15 := rfl
@[simp] theorem fin16 : (16 : Fin 113).val = 16 := rfl
@[simp] theorem fin17 : (17 : Fin 113).val = 17 := rfl
@[simp] theorem fin18 : (18 : Fin 113).val = 18 := rfl
@[simp] theorem fin19 : (19 : Fin 113).val = 19 := rfl
@[simp] theorem fin20 : (20 : Fin 113).val = 20 := rfl
@[simp] theorem fin21 : (21 : Fin 113).val = 21 := rfl
@[simp] theorem fin22 : (22 : Fin 113).val = 22 := rfl
@[simp] theorem fin23 : (23 : Fin 113).val = 23 := rfl
@[simp] theorem fin24 : (24 : Fin 113).val = 24 := rfl
@[simp] theorem fin25 : (25 : Fin 113).val = 25 := rfl
@[simp] theorem fin26 : (26 : Fin 113).val = 26 := rfl
@[simp] theorem fin27 : (27 : Fin 113).val = 27 := rfl
@[simp] theorem fin28 : (28 : Fin 113).val = 28 := rfl
@[simp] theorem fin29 : (29 : Fin 113).val = 29 := rfl
@[simp] theorem fin30 : (30 : Fin 113).val = 30 := rfl
@[simp] theorem fin31 : (31 : Fin 113).val = 31 := rfl
@[simp] theorem fin32 : (32 : Fin 113).val = 32 := rfl
@[simp] theorem fin33 : (33 : Fin 113).val = 33 := rfl
@[simp] theorem fin34 : (34 : Fin 113).val = 34 := rfl
@[simp] theorem fin35 : (35 : Fin 113).val = 35 := rfl
@[simp] theorem fin36 : (36 : Fin 113).val = 36 := rfl
@[simp] theorem fin37 : (37 : Fin 113).val = 37 := rfl
@[simp] theorem fin38 : (38 : Fin 113).val = 38 := rfl
@[simp] theorem fin39 : (39 : Fin 113).val = 39 := rfl
@[simp] theorem fin40 : (40 : Fin 113).val = 40 := rfl
@[simp] theorem fin41 : (41 : Fin 113).val = 41 := rfl
@[simp] theorem fin42 : (42 : Fin 113).val = 42 := rfl
@[simp] theorem fin43 : (43 : Fin 113).val = 43 := rfl
@[simp] theorem fin44 : (44 : Fin 113).val = 44 := rfl
@[simp] theorem fin45 : (45 : Fin 113).val = 45 := rfl
@[simp] theorem fin46 : (46 : Fin 113).val = 46 := rfl
@[simp] theorem fin47 : (47 : Fin 113).val = 47 := rfl
@[simp] theorem fin48 : (48 : Fin 113).val = 48 := rfl
@[simp] theorem fin49 : (49 : Fin 113).val = 49 := rfl
@[simp] theorem fin50 : (50 : Fin 113).val = 50 := rfl
@[simp] theorem fin51 : (51 : Fin 113).val = 51 := rfl
@[simp] theorem fin52 : (52 : Fin 113).val = 52 := rfl
@[simp] theorem fin53 : (53 : Fin 113).val = 53 := rfl
@[simp] theorem fin54 : (54 : Fin 113).val = 54 := rfl
@[simp] theorem fin55 : (55 : Fin 113).val = 55 := rfl
@[simp] theorem fin56 : (56 : Fin 113).val = 56 := rfl
@[simp] theorem fin57 : (57 : Fin 113).val = 57 := rfl
@[simp] theorem fin58 : (58 : Fin 113).val = 58 := rfl
@[simp] theorem fin59 : (59 : Fin 113).val = 59 := rfl
@[simp] theorem fin60 : (60 : Fin 113).val = 60 := rfl
@[simp] theorem fin61 : (61 : Fin 113).val = 61 := rfl
@[simp] theorem fin62 : (62 : Fin 113).val = 62 := rfl
@[simp] theorem fin63 : (63 : Fin 113).val = 63 := rfl
@[simp] theorem fin64 : (64 : Fin 113).val = 64 := rfl
@[simp] theorem fin65 : (65 : Fin 113).val = 65 := rfl
@[simp] theorem fin66 : (66 : Fin 113).val = 66 := rfl
@[simp] theorem fin67 : (67 : Fin 113).val = 67 := rfl
@[simp] theorem fin68 : (68 : Fin 113).val = 68 := rfl
@[simp] theorem fin69 : (69 : Fin 113).val = 69 := rfl
@[simp] theorem fin70 : (70 : Fin 113).val = 70 := rfl
@[simp] theorem fin71 : (71 : Fin 113).val = 71 := rfl
@[simp] theorem fin72 : (72 : Fin 113).val = 72 := rfl
@[simp] theorem fin73 : (73 : Fin 113).val = 73 := rfl
@[simp] theorem fin74 : (74 : Fin 113).val = 74 := rfl
@[simp] theorem fin75 : (75 : Fin 113).val = 75 := rfl
@[simp] theorem fin76 : (76 : Fin 113).val = 76 := rfl
@[simp] theorem fin77 : (77 : Fin 113).val = 77 := rfl
@[simp] theorem fin78 : (78 : Fin 113).val = 78 := rfl
@[simp] theorem fin79 : (79 : Fin 113).val = 79 := rfl
@[simp] theorem fin80 : (80 : Fin 113).val = 80 := rfl
@[simp] theorem fin81 : (81 : Fin 113).val = 81 := rfl
@[simp] theorem fin82 : (82 : Fin 113).val = 82 := rfl
@[simp] theorem fin83 : (83 : Fin 113).val = 83 := rfl
@[simp] theorem fin84 : (84 : Fin 113).val = 84 := rfl
@[simp] theorem fin85 : (85 : Fin 113).val = 85 := rfl
@[simp] theorem fin86 : (86 : Fin 113).val = 86 := rfl
@[simp] theorem fin87 : (87 : Fin 113).val = 87 := rfl
@[simp] theorem fin88 : (88 : Fin 113).val = 88 := rfl
@[simp] theorem fin89 : (89 : Fin 113).val = 89 := rfl
@[simp] theorem fin90 : (90 : Fin 113).val = 90 := rfl
@[simp] theorem fin91 : (91 : Fin 113).val = 91 := rfl
@[simp] theorem fin92 : (92 : Fin 113).val = 92 := rfl
@[simp] theorem fin93 : (93 : Fin 113).val = 93 := rfl
@[simp] theorem fin94 : (94 : Fin 113).val = 94 := rfl
@[simp] theorem fin95 : (95 : Fin 113).val = 95 := rfl
@[simp] theorem fin96 : (96 : Fin 113).val = 96 := rfl
@[simp] theorem fin97 : (97 : Fin 113).val = 97 := rfl
@[simp] theorem fin98 : (98 : Fin 113).val = 98 := rfl
@[simp] theorem fin99 : (99 : Fin 113).val = 99 := rfl
@[simp] theorem fin100 : (100 : Fin 113).val = 100 := rfl
@[simp] theorem fin101 : (101 : Fin 113).val = 101 := rfl
@[simp] theorem fin102 : (102 : Fin 113).val = 102 := rfl
@[simp] theorem fin103 : (103 : Fin 113).val = 103 := rfl
@[simp] theorem fin104 : (104 : Fin 113).val = 104 := rfl
@[simp] theorem fin105 : (105 : Fin 113).val = 105 := rfl
@[simp] theorem fin106 : (106 : Fin 113).val = 106 := rfl
@[simp] theorem fin107 : (107 : Fin 113).val = 107 := rfl
@[simp] theorem fin108 : (108 : Fin 113).val = 108 := rfl
@[simp] theorem fin109 : (109 : Fin 113).val = 109 := rfl
@[simp] theorem fin110 : (110 : Fin 113).val = 110 := rfl
@[simp] theorem fin111 : (111 : Fin 113).val = 111 := rfl
@[simp] theorem fin112 : (112 : Fin 113).val = 112 := rfl

def effect (i : Fin 113) (s : Cpu) : Cpu :=
  match i.val with
  | 0 => ((s.setFlags (Flags.sub .q s.regs.rsp 232 s.flags)).setReg .q .rsp (s.regs.rsp-232)).setRip (s.rip+7)
  | 1 => store s (s.regs.rsp+32) s.regs.rdi 5
  | 2 => store s (s.regs.rsp+40) s.regs.rsi 5
  | 3 => store s (s.regs.rsp+48) s.regs.rdx 5
  | 4 => load s .rcx (s.regs.rsi) 3
  | 5 => store s (s.regs.rsp+64) s.regs.rcx 5
  | 6 => ((s.setFlags (Flags.add .q s.regs.rcx s.regs.rdi s.flags)).setReg .q .rcx (s.regs.rcx+s.regs.rdi)).setRip (s.rip+3)
  | 7 => load s .r8 (s.regs.rcx+8) 4
  | 8 => (s.setReg .q .r9 0).setRip (s.rip+7)
  | 9 => (s.undefBit.2.setFlags (Flags.logic .q (s.regs.r8 &&& 1024) s.undefBit.1 s.flags)).setRip (s.rip+7)
  | 10 => if Cc.eval .ne s.flags then s.setRipChecked (s.rip+2+40) else s.setRip (s.rip+2)
  | 11 => load s .r9 (s.regs.rcx+1488) 7
  | 12 => (s.setReg .q .r10 1).setRip (s.rip+7)
  | 13 => (s.undefBit.2.setFlags (Flags.logic .q (s.regs.r8 &&& 2) s.undefBit.1 s.flags)).setRip (s.rip+7)
  | 14 => if Cc.eval .e s.flags then s.setRipChecked (s.rip+2+7) else s.setRip (s.rip+2)
  | 15 => (s.setReg .q .r10 2).setRip (s.rip+7)
  | 16 => ((s.setFlags (Flags.add .q s.regs.r10 s.regs.r9 s.flags)).setReg .q .r10 (s.regs.r10+s.regs.r9)).setRip (s.rip+3)
  | 17 => store s (s.regs.rcx+1488) s.regs.r10 7
  | 18 => store s (s.regs.rsp+72) s.regs.r9 5
  | 19 => (s.setReg .q .r8 1).setRip (s.rip+7)
  | 20 => store s (s.regs.rsp+80) s.regs.r8 5
  | 21 => (s.setReg .q .rsi (s.regs.rsp+64)).setRip (s.rip+5)
  | 22 => (s.setReg .q .rdx (s.regs.rsp+88)).setRip (s.rip+5)
  | 23 => callEffect (-77997) s
  | 24 => load s .rcx (s.regs.rsp+88) 5
  | 25 => (s.undefBit.2.setFlags (Flags.logic .q s.regs.rcx s.undefBit.1 s.flags)).setRip (s.rip+3)
  | 26 => if Cc.eval .e s.flags then s.setRipChecked (s.rip+6+397) else s.setRip (s.rip+6)
  | 27 => load s .rdi (s.regs.rsp+32) 5
  | 28 => load s .r8 (s.regs.rsp+40) 5
  | 29 => store s (s.regs.rsp+64) s.regs.rcx 5
  | 30 => ((s.setFlags (Flags.add .q s.regs.rcx s.regs.rdi s.flags)).setReg .q .rcx (s.regs.rcx+s.regs.rdi)).setRip (s.rip+3)
  | 31 => (s.setReg .q .r9 3).setRip (s.rip+7)
  | 32 => store s (s.regs.rcx+24) s.regs.r9 4
  | 33 => load s .r9 (s.regs.r8+8) 4
  | 34 => store s (s.regs.rcx+352) s.regs.r9 7
  | 35 => load s .r9 (s.regs.r8+16) 4
  | 36 => store s (s.regs.rcx+48) s.regs.r9 4
  | 37 => load s .r9 (s.regs.r8+24) 4
  | 38 => store s (s.regs.rcx+288) s.regs.r9 7
  | 39 => load s .r9 (s.regs.r8+32) 4
  | 40 => store s (s.regs.rcx+296) s.regs.r9 7
  | 41 => (s.setReg .q .r9 19).setRip (s.rip+7)
  | 42 => store s (s.regs.rsp+72) s.regs.r9 5
  | 43 => (s.setReg .q .rsi (s.regs.rsp+64)).setRip (s.rip+5)
  | 44 => (s.setReg .q .rdx (s.rip+18446744073709464934#64)).setRip (s.rip+7)
  | 45 => callEffect (-76494) s
  | 46 => (s.undefBit.2.setFlags (Flags.logic .q s.regs.rax s.undefBit.1 s.flags)).setRip (s.rip+3)
  | 47 => if Cc.eval .ne s.flags then s.setRipChecked (s.rip+2+30) else s.setRip (s.rip+2)
  | 48 => load s .rdi (s.regs.rsp+32) 5
  | 49 => (s.setReg .q .rsi (s.regs.rsp+64)).setRip (s.rip+5)
  | 50 => callEffect (-75986) s
  | 51 => (s.undefBit.2.setFlags (Flags.logic .q s.regs.rax s.undefBit.1 s.flags)).setRip (s.rip+3)
  | 52 => if Cc.eval .ne s.flags then s.setRipChecked (s.rip+2+10) else s.setRip (s.rip+2)
  | 53 => load s .rcx (s.regs.rsp+64) 5
  | 54 => s.setRipChecked (s.rip+5+(289))
  | 55 => load s .rdi (s.regs.rsp+32) 5
  | 56 => load s .rcx (s.regs.rsp+64) 5
  | 57 => ((s.setFlags (Flags.add .q s.regs.rcx s.regs.rdi s.flags)).setReg .q .rcx (s.regs.rcx+s.regs.rdi)).setRip (s.rip+3)
  | 58 => load s .r8 (s.regs.rsp+40) 5
  | 59 => load s .r8 (s.regs.r8) 3
  | 60 => store s (s.regs.rsp+96) s.regs.r8 5
  | 61 => (s.setReg .q .r9 0).setRip (s.rip+7)
  | 62 => store s (s.regs.rsp+72) s.regs.r9 5
  | 63 => store s (s.regs.rsp+120) s.regs.r9 5
  | 64 => load s .r9 (s.regs.rcx+288) 7
  | 65 => store s (s.regs.rsp+80) s.regs.r9 5
  | 66 => (s.setReg .q .r9 (s.regs.r8+1520)).setRip (s.rip+7)
  | 67 => store s (s.regs.rsp+104) s.regs.r9 5
  | 68 => ((s.setFlags (Flags.add .q s.regs.r8 s.regs.rdi s.flags)).setReg .q .r8 (s.regs.r8+s.regs.rdi)).setRip (s.rip+3)
  | 69 => load s .r9 (s.regs.r8+1520) 7
  | 70 => store s (s.regs.rsp+88) s.regs.r9 5
  | 71 => load s .r9 (s.regs.r8+1528) 7
  | 72 => store s (s.regs.rsp+176) s.regs.r9 8
  | 73 => load s .r9 (s.regs.r8+1544) 7
  | 74 => store s (s.regs.rsp+184) s.regs.r9 8
  | 75 => load s .r9 (s.regs.r8+1464) 7
  | 76 => store s (s.regs.rsp+192) s.regs.r9 8
  | 77 => load s .r9 (s.regs.rcx+24) 4
  | 78 => store s (s.regs.rsp+128) s.regs.r9 8
  | 79 => load s .r9 (s.regs.rcx+96) 4
  | 80 => store s (s.regs.rsp+136) s.regs.r9 8
  | 81 => load s .r9 (s.regs.rcx+104) 4
  | 82 => store s (s.regs.rsp+144) s.regs.r9 8
  | 83 => load s .r9 (s.regs.rcx) 3
  | 84 => shift s .shl .r9 32 (s.regs.r9 <<< (32 : Nat))
  | 85 => shift s .shr .r9 32 (s.regs.r9 >>> (32 : Nat))
  | 86 => store s (s.regs.rsp+152) s.regs.r9 8
  | 87 => load s .r9 (s.regs.rcx+112) 4
  | 88 => store s (s.regs.rsp+160) s.regs.r9 8
  | 89 => (s.setReg .q .r10 (-1)).setRip (s.rip+7)
  | 90 => store s (s.regs.rsp+168) s.regs.r10 8
  | 91 => (s.setReg .q .r11 0).setRip (s.rip+7)
  | 92 => (s.setFlags (Flags.sub .q s.regs.r9 s.regs.r10 s.flags)).setRip (s.rip+3)
  | 93 => if Cc.eval .e s.flags then s.setRipChecked (s.rip+2+25) else s.setRip (s.rip+2)
  | 94 => load s .r11 (s.regs.rdi+1312) 7
  | 95 => (s.setReg .q .r10 368).setRip (s.rip+7)
  | 96 => multiplied s .r9 s.regs.r9 s.regs.r10 4
  | 97 => ((s.setFlags (Flags.add .q s.regs.r11 s.regs.r9 s.flags)).setReg .q .r11 (s.regs.r11+s.regs.r9)).setRip (s.rip+3)
  | 98 => ((s.setFlags (Flags.add .q s.regs.r11 120 s.flags)).setReg .q .r11 (s.regs.r11+120)).setRip (s.rip+4)
  | 99 => store s (s.regs.rsp+112) s.regs.r11 5
  | 100 => (s.setReg .q .rsi (s.regs.rsp+64)).setRip (s.rip+5)
  | 101 => callEffect (-1462) s
  | 102 => s.setRipChecked (s.rip+2+(19))
  | 103 => load s .rdi (s.regs.rsp+32) 5
  | 104 => load s .rsi (s.regs.rsp+40) 5
  | 105 => ((s.setFlags (Flags.add .q s.regs.rsi 24 s.flags)).setReg .q .rsi (s.regs.rsi+24)).setRip (s.rip+4)
  | 106 => callEffect (-111787) s
  | 107 => (s.setReg .q .rcx 0).setRip (s.rip+7)
  | 108 => load s .rdx (s.regs.rsp+48) 5
  | 109 => store s (s.regs.rdx) s.regs.rcx 3
  | 110 => (s.setReg .q .rax 0).setRip (s.rip+7)
  | 111 => ((s.setFlags (Flags.add .q s.regs.rsp 232 s.flags)).setReg .q .rsp (s.regs.rsp+232)).setRip (s.rip+7)
  | _ => (s.setReg .q .rsp (s.regs.rsp+8)).setRip (s.mem.readSize .q s.regs.rsp)

set_option maxRecDepth 1000000
set_option maxHeartbeats 1500000

end Libp2p.StreamOpen.X86_64
