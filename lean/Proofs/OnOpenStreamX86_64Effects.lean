import Proofs.HandleX86_64Steps
import Proofs.OnStreamCloseX86_64Steps
import Proofs.VarintPutX86_64
import Models.OnOpenStreamX86_64
import Proofs.ShellSizeX86_64Steps
import Proofs.ShellAddressX86_64Steps

namespace Libp2p.OnOpenStream.X86_64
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

@[simp] theorem fin0 : (0 : Fin 93).val = 0 := rfl
@[simp] theorem fin1 : (1 : Fin 93).val = 1 := rfl
@[simp] theorem fin2 : (2 : Fin 93).val = 2 := rfl
@[simp] theorem fin3 : (3 : Fin 93).val = 3 := rfl
@[simp] theorem fin4 : (4 : Fin 93).val = 4 := rfl
@[simp] theorem fin5 : (5 : Fin 93).val = 5 := rfl
@[simp] theorem fin6 : (6 : Fin 93).val = 6 := rfl
@[simp] theorem fin7 : (7 : Fin 93).val = 7 := rfl
@[simp] theorem fin8 : (8 : Fin 93).val = 8 := rfl
@[simp] theorem fin9 : (9 : Fin 93).val = 9 := rfl
@[simp] theorem fin10 : (10 : Fin 93).val = 10 := rfl
@[simp] theorem fin11 : (11 : Fin 93).val = 11 := rfl
@[simp] theorem fin12 : (12 : Fin 93).val = 12 := rfl
@[simp] theorem fin13 : (13 : Fin 93).val = 13 := rfl
@[simp] theorem fin14 : (14 : Fin 93).val = 14 := rfl
@[simp] theorem fin15 : (15 : Fin 93).val = 15 := rfl
@[simp] theorem fin16 : (16 : Fin 93).val = 16 := rfl
@[simp] theorem fin17 : (17 : Fin 93).val = 17 := rfl
@[simp] theorem fin18 : (18 : Fin 93).val = 18 := rfl
@[simp] theorem fin19 : (19 : Fin 93).val = 19 := rfl
@[simp] theorem fin20 : (20 : Fin 93).val = 20 := rfl
@[simp] theorem fin21 : (21 : Fin 93).val = 21 := rfl
@[simp] theorem fin22 : (22 : Fin 93).val = 22 := rfl
@[simp] theorem fin23 : (23 : Fin 93).val = 23 := rfl
@[simp] theorem fin24 : (24 : Fin 93).val = 24 := rfl
@[simp] theorem fin25 : (25 : Fin 93).val = 25 := rfl
@[simp] theorem fin26 : (26 : Fin 93).val = 26 := rfl
@[simp] theorem fin27 : (27 : Fin 93).val = 27 := rfl
@[simp] theorem fin28 : (28 : Fin 93).val = 28 := rfl
@[simp] theorem fin29 : (29 : Fin 93).val = 29 := rfl
@[simp] theorem fin30 : (30 : Fin 93).val = 30 := rfl
@[simp] theorem fin31 : (31 : Fin 93).val = 31 := rfl
@[simp] theorem fin32 : (32 : Fin 93).val = 32 := rfl
@[simp] theorem fin33 : (33 : Fin 93).val = 33 := rfl
@[simp] theorem fin34 : (34 : Fin 93).val = 34 := rfl
@[simp] theorem fin35 : (35 : Fin 93).val = 35 := rfl
@[simp] theorem fin36 : (36 : Fin 93).val = 36 := rfl
@[simp] theorem fin37 : (37 : Fin 93).val = 37 := rfl
@[simp] theorem fin38 : (38 : Fin 93).val = 38 := rfl
@[simp] theorem fin39 : (39 : Fin 93).val = 39 := rfl
@[simp] theorem fin40 : (40 : Fin 93).val = 40 := rfl
@[simp] theorem fin41 : (41 : Fin 93).val = 41 := rfl
@[simp] theorem fin42 : (42 : Fin 93).val = 42 := rfl
@[simp] theorem fin43 : (43 : Fin 93).val = 43 := rfl
@[simp] theorem fin44 : (44 : Fin 93).val = 44 := rfl
@[simp] theorem fin45 : (45 : Fin 93).val = 45 := rfl
@[simp] theorem fin46 : (46 : Fin 93).val = 46 := rfl
@[simp] theorem fin47 : (47 : Fin 93).val = 47 := rfl
@[simp] theorem fin48 : (48 : Fin 93).val = 48 := rfl
@[simp] theorem fin49 : (49 : Fin 93).val = 49 := rfl
@[simp] theorem fin50 : (50 : Fin 93).val = 50 := rfl
@[simp] theorem fin51 : (51 : Fin 93).val = 51 := rfl
@[simp] theorem fin52 : (52 : Fin 93).val = 52 := rfl
@[simp] theorem fin53 : (53 : Fin 93).val = 53 := rfl
@[simp] theorem fin54 : (54 : Fin 93).val = 54 := rfl
@[simp] theorem fin55 : (55 : Fin 93).val = 55 := rfl
@[simp] theorem fin56 : (56 : Fin 93).val = 56 := rfl
@[simp] theorem fin57 : (57 : Fin 93).val = 57 := rfl
@[simp] theorem fin58 : (58 : Fin 93).val = 58 := rfl
@[simp] theorem fin59 : (59 : Fin 93).val = 59 := rfl
@[simp] theorem fin60 : (60 : Fin 93).val = 60 := rfl
@[simp] theorem fin61 : (61 : Fin 93).val = 61 := rfl
@[simp] theorem fin62 : (62 : Fin 93).val = 62 := rfl
@[simp] theorem fin63 : (63 : Fin 93).val = 63 := rfl
@[simp] theorem fin64 : (64 : Fin 93).val = 64 := rfl
@[simp] theorem fin65 : (65 : Fin 93).val = 65 := rfl
@[simp] theorem fin66 : (66 : Fin 93).val = 66 := rfl
@[simp] theorem fin67 : (67 : Fin 93).val = 67 := rfl
@[simp] theorem fin68 : (68 : Fin 93).val = 68 := rfl
@[simp] theorem fin69 : (69 : Fin 93).val = 69 := rfl
@[simp] theorem fin70 : (70 : Fin 93).val = 70 := rfl
@[simp] theorem fin71 : (71 : Fin 93).val = 71 := rfl
@[simp] theorem fin72 : (72 : Fin 93).val = 72 := rfl
@[simp] theorem fin73 : (73 : Fin 93).val = 73 := rfl
@[simp] theorem fin74 : (74 : Fin 93).val = 74 := rfl
@[simp] theorem fin75 : (75 : Fin 93).val = 75 := rfl
@[simp] theorem fin76 : (76 : Fin 93).val = 76 := rfl
@[simp] theorem fin77 : (77 : Fin 93).val = 77 := rfl
@[simp] theorem fin78 : (78 : Fin 93).val = 78 := rfl
@[simp] theorem fin79 : (79 : Fin 93).val = 79 := rfl
@[simp] theorem fin80 : (80 : Fin 93).val = 80 := rfl
@[simp] theorem fin81 : (81 : Fin 93).val = 81 := rfl
@[simp] theorem fin82 : (82 : Fin 93).val = 82 := rfl
@[simp] theorem fin83 : (83 : Fin 93).val = 83 := rfl
@[simp] theorem fin84 : (84 : Fin 93).val = 84 := rfl
@[simp] theorem fin85 : (85 : Fin 93).val = 85 := rfl
@[simp] theorem fin86 : (86 : Fin 93).val = 86 := rfl
@[simp] theorem fin87 : (87 : Fin 93).val = 87 := rfl
@[simp] theorem fin88 : (88 : Fin 93).val = 88 := rfl
@[simp] theorem fin89 : (89 : Fin 93).val = 89 := rfl
@[simp] theorem fin90 : (90 : Fin 93).val = 90 := rfl
@[simp] theorem fin91 : (91 : Fin 93).val = 91 := rfl
@[simp] theorem fin92 : (92 : Fin 93).val = 92 := rfl

def effect (i : Fin 93) (s : Cpu) : Cpu :=
  match i.val with
  | 0 => ((s.setFlags (Flags.sub .q s.regs.rsp 152 s.flags)).setReg .q .rsp (s.regs.rsp-152)).setRip (s.rip+7)
  | 1 => store s (s.regs.rsp+32) s.regs.rdi 5
  | 2 => store s (s.regs.rsp+40) s.regs.rsi 5
  | 3 => store s (s.regs.rsp+48) s.regs.rdx 5
  | 4 => (s.setReg .q .rcx 6).setRip (s.rip+7)
  | 5 => store s (s.regs.rsp+56) s.regs.rcx 5
  | 6 => ((s.setFlags (Flags.add .q s.regs.rsi 16 s.flags)).setReg .q .rsi (s.regs.rsi+16)).setRip (s.rip+4)
  | 7 => (s.setReg .q .rdx (s.regs.rsp+88)).setRip (s.rip+5)
  | 8 => callEffect (-100144) s
  | 9 => load s .r8 (s.regs.rsp+88) 5
  | 10 => (s.undefBit.2.setFlags (Flags.logic .q s.regs.r8 s.undefBit.1 s.flags)).setRip (s.rip+3)
  | 11 => if Cc.eval .e s.flags then s.setRipChecked (s.rip+6+288) else s.setRip (s.rip+6)
  | 12 => load s .rdi (s.regs.rsp+32) 5
  | 13 => ((s.setFlags (Flags.add .q s.regs.r8 s.regs.rdi s.flags)).setReg .q .r8 (s.regs.r8+s.regs.rdi)).setRip (s.rip+3)
  | 14 => load s .r9 (s.regs.r8+8) 4
  | 15 => (s.setReg .q .r10 1680).setRip (s.rip+7)
  | 16 => multiplied s .r9 s.regs.r9 s.regs.r10 4
  | 17 => load s .r8 (s.regs.rdi+1296) 7
  | 18 => ((s.setFlags (Flags.add .q s.regs.r8 s.regs.r9 s.flags)).setReg .q .r8 (s.regs.r8+s.regs.r9)).setRip (s.rip+3)
  | 19 => store s (s.regs.rsp+64) s.regs.r8 5
  | 20 => ((s.setFlags (Flags.add .q s.regs.r8 s.regs.rdi s.flags)).setReg .q .r8 (s.regs.r8+s.regs.rdi)).setRip (s.rip+3)
  | 21 => load s .r9 (s.regs.r8) 3
  | 22 => shift s .shr .r9 32 (s.regs.r9 >>> (32 : Nat))
  | 23 => (s.setFlags (Flags.sub .q s.regs.r9 6 s.flags)).setRip (s.rip+4)
  | 24 => if Cc.eval .ne s.flags then s.setRipChecked (s.rip+6+230) else s.setRip (s.rip+6)
  | 25 => (s.setReg .q .rcx 4).setRip (s.rip+7)
  | 26 => store s (s.regs.rsp+56) s.regs.rcx 5
  | 27 => load s .rsi (s.regs.rsp+40) 5
  | 28 => load s .r9 (s.regs.rsi+32) 4
  | 29 => store s (s.regs.rsp+80) s.regs.r9 5
  | 30 => (s.setReg .q .r10 136).setRip (s.rip+7)
  | 31 => multiplied s .r9 s.regs.r9 s.regs.r10 4
  | 32 => store s (s.regs.rsp+96) s.regs.r9 5
  | 33 => (s.setReg .q .rsi (s.regs.rsp+96)).setRip (s.rip+5)
  | 34 => (s.setReg .q .rdx (s.regs.rsp+72)).setRip (s.rip+5)
  | 35 => callEffect (447) s
  | 36 => load s .rdx (s.regs.rsp+72) 5
  | 37 => (s.undefBit.2.setFlags (Flags.logic .q s.regs.rdx s.undefBit.1 s.flags)).setRip (s.rip+3)
  | 38 => if Cc.eval .e s.flags then s.setRipChecked (s.rip+6+159) else s.setRip (s.rip+6)
  | 39 => load s .rdi (s.regs.rsp+32) 5
  | 40 => ((s.setFlags (Flags.add .q s.regs.rdx s.regs.rdi s.flags)).setReg .q .rdx (s.regs.rdx+s.regs.rdi)).setRip (s.rip+3)
  | 41 => load s .rsi (s.regs.rsp+40) 5
  | 42 => ((s.setFlags (Flags.add .q s.regs.rsi 40 s.flags)).setReg .q .rsi (s.regs.rsi+40)).setRip (s.rip+4)
  | 43 => load s .r9 (s.regs.rsp+96) 5
  | 44 => store s (s.regs.rsp+104) s.regs.r9 5
  | 45 => store s (s.regs.rsp+128) s.regs.r9 8
  | 46 => (s.setReg .q .rcx 0).setRip (s.rip+7)
  | 47 => store s (s.regs.rsp+88) s.regs.rcx 5
  | 48 => store s (s.regs.rsp+112) s.regs.rcx 5
  | 49 => store s (s.regs.rsp+120) s.regs.rcx 5
  | 50 => (s.setReg .q .rdi (s.regs.rsp+88)).setRip (s.rip+5)
  | 51 => callEffect (-102434) s
  | 52 => load s .r8 (s.regs.rsp+64) 5
  | 53 => store s (s.regs.rsp+88) s.regs.r8 5
  | 54 => (s.setReg .q .rcx 3).setRip (s.rip+7)
  | 55 => store s (s.regs.rsp+96) s.regs.rcx 5
  | 56 => load s .rsi (s.regs.rsp+40) 5
  | 57 => load s .rcx (s.regs.rsi+24) 4
  | 58 => store s (s.regs.rsp+104) s.regs.rcx 5
  | 59 => load s .r8 (s.regs.rsp+72) 5
  | 60 => store s (s.regs.rsp+112) s.regs.r8 5
  | 61 => load s .r8 (s.regs.rsp+80) 5
  | 62 => store s (s.regs.rsp+120) s.regs.r8 5
  | 63 => load s .rdi (s.regs.rsp+32) 5
  | 64 => (s.setReg .q .rsi (s.regs.rsp+88)).setRip (s.rip+5)
  | 65 => (s.setReg .q .rdx (s.regs.rsp+128)).setRip (s.rip+8)
  | 66 => callEffect (9439) s
  | 67 => load s .rcx (s.regs.rsp+128) 8
  | 68 => (s.undefBit.2.setFlags (Flags.logic .q s.regs.rcx s.undefBit.1 s.flags)).setRip (s.rip+3)
  | 69 => if Cc.eval .ne s.flags then s.setRipChecked (s.rip+2+89) else s.setRip (s.rip+2)
  | 70 => (s.setReg .q .rcx 32).setRip (s.rip+7)
  | 71 => store s (s.regs.rsp+88) s.regs.rcx 5
  | 72 => (s.setReg .q .rcx 12).setRip (s.rip+7)
  | 73 => store s (s.regs.rsp+96) s.regs.rcx 5
  | 74 => load s .rdi (s.regs.rsp+48) 5
  | 75 => (s.setReg .q .rsi (s.regs.rsp+88)).setRip (s.rip+5)
  | 76 => callEffect (-100901) s
  | 77 => (s.undefBit.2.setFlags (Flags.logic .q s.regs.rax s.undefBit.1 s.flags)).setRip (s.rip+3)
  | 78 => if Cc.eval .ne s.flags then s.setRipChecked (s.rip+2+45) else s.setRip (s.rip+2)
  | 79 => load s .r8 (s.regs.rsp+48) 5
  | 80 => load s .r9 (s.regs.r8+8) 4
  | 81 => load s .r10 (s.regs.r8+16) 4
  | 82 => ((s.setFlags (Flags.add .q s.regs.r8 s.regs.r9 s.flags)).setReg .q .r8 (s.regs.r8+s.regs.r9)).setRip (s.rip+3)
  | 83 => ((s.setFlags (Flags.add .q s.regs.r8 s.regs.r10 s.flags)).setReg .q .r8 (s.regs.r8+s.regs.r10)).setRip (s.rip+3)
  | 84 => ((s.setFlags (Flags.sub .q s.regs.r8 32 s.flags)).setReg .q .r8 (s.regs.r8-32)).setRip (s.rip+4)
  | 85 => load s .rsi (s.regs.rsp+40) 5
  | 86 => load s .rcx (s.regs.rsi+24) 4
  | 87 => store s (s.regs.r8+16) s.regs.rcx 4
  | 88 => load s .rcx (s.regs.rsp+56) 5
  | 89 => store s (s.regs.r8+24) s.regs.rcx 4
  | 90 => (s.setReg .q .rax 0).setRip (s.rip+7)
  | 91 => ((s.setFlags (Flags.add .q s.regs.rsp 152 s.flags)).setReg .q .rsp (s.regs.rsp+152)).setRip (s.rip+7)
  | _ => (s.setReg .q .rsp (s.regs.rsp+8)).setRip (s.mem.readSize .q s.regs.rsp)

set_option maxRecDepth 1000000
set_option maxHeartbeats 1500000

end Libp2p.OnOpenStream.X86_64
