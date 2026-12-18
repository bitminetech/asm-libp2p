import Proofs.HandleX86_64Steps
import Proofs.OnStreamCloseX86_64Steps
import Proofs.VarintPutX86_64
import Models.GossipPeerUpX86_64
import Proofs.ShellSizeX86_64Steps
import Proofs.ShellAddressX86_64Steps

namespace Libp2p.GossipPeerUp.X86_64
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

@[simp] theorem fin0 : (0 : Fin 65).val = 0 := rfl
@[simp] theorem fin1 : (1 : Fin 65).val = 1 := rfl
@[simp] theorem fin2 : (2 : Fin 65).val = 2 := rfl
@[simp] theorem fin3 : (3 : Fin 65).val = 3 := rfl
@[simp] theorem fin4 : (4 : Fin 65).val = 4 := rfl
@[simp] theorem fin5 : (5 : Fin 65).val = 5 := rfl
@[simp] theorem fin6 : (6 : Fin 65).val = 6 := rfl
@[simp] theorem fin7 : (7 : Fin 65).val = 7 := rfl
@[simp] theorem fin8 : (8 : Fin 65).val = 8 := rfl
@[simp] theorem fin9 : (9 : Fin 65).val = 9 := rfl
@[simp] theorem fin10 : (10 : Fin 65).val = 10 := rfl
@[simp] theorem fin11 : (11 : Fin 65).val = 11 := rfl
@[simp] theorem fin12 : (12 : Fin 65).val = 12 := rfl
@[simp] theorem fin13 : (13 : Fin 65).val = 13 := rfl
@[simp] theorem fin14 : (14 : Fin 65).val = 14 := rfl
@[simp] theorem fin15 : (15 : Fin 65).val = 15 := rfl
@[simp] theorem fin16 : (16 : Fin 65).val = 16 := rfl
@[simp] theorem fin17 : (17 : Fin 65).val = 17 := rfl
@[simp] theorem fin18 : (18 : Fin 65).val = 18 := rfl
@[simp] theorem fin19 : (19 : Fin 65).val = 19 := rfl
@[simp] theorem fin20 : (20 : Fin 65).val = 20 := rfl
@[simp] theorem fin21 : (21 : Fin 65).val = 21 := rfl
@[simp] theorem fin22 : (22 : Fin 65).val = 22 := rfl
@[simp] theorem fin23 : (23 : Fin 65).val = 23 := rfl
@[simp] theorem fin24 : (24 : Fin 65).val = 24 := rfl
@[simp] theorem fin25 : (25 : Fin 65).val = 25 := rfl
@[simp] theorem fin26 : (26 : Fin 65).val = 26 := rfl
@[simp] theorem fin27 : (27 : Fin 65).val = 27 := rfl
@[simp] theorem fin28 : (28 : Fin 65).val = 28 := rfl
@[simp] theorem fin29 : (29 : Fin 65).val = 29 := rfl
@[simp] theorem fin30 : (30 : Fin 65).val = 30 := rfl
@[simp] theorem fin31 : (31 : Fin 65).val = 31 := rfl
@[simp] theorem fin32 : (32 : Fin 65).val = 32 := rfl
@[simp] theorem fin33 : (33 : Fin 65).val = 33 := rfl
@[simp] theorem fin34 : (34 : Fin 65).val = 34 := rfl
@[simp] theorem fin35 : (35 : Fin 65).val = 35 := rfl
@[simp] theorem fin36 : (36 : Fin 65).val = 36 := rfl
@[simp] theorem fin37 : (37 : Fin 65).val = 37 := rfl
@[simp] theorem fin38 : (38 : Fin 65).val = 38 := rfl
@[simp] theorem fin39 : (39 : Fin 65).val = 39 := rfl
@[simp] theorem fin40 : (40 : Fin 65).val = 40 := rfl
@[simp] theorem fin41 : (41 : Fin 65).val = 41 := rfl
@[simp] theorem fin42 : (42 : Fin 65).val = 42 := rfl
@[simp] theorem fin43 : (43 : Fin 65).val = 43 := rfl
@[simp] theorem fin44 : (44 : Fin 65).val = 44 := rfl
@[simp] theorem fin45 : (45 : Fin 65).val = 45 := rfl
@[simp] theorem fin46 : (46 : Fin 65).val = 46 := rfl
@[simp] theorem fin47 : (47 : Fin 65).val = 47 := rfl
@[simp] theorem fin48 : (48 : Fin 65).val = 48 := rfl
@[simp] theorem fin49 : (49 : Fin 65).val = 49 := rfl
@[simp] theorem fin50 : (50 : Fin 65).val = 50 := rfl
@[simp] theorem fin51 : (51 : Fin 65).val = 51 := rfl
@[simp] theorem fin52 : (52 : Fin 65).val = 52 := rfl
@[simp] theorem fin53 : (53 : Fin 65).val = 53 := rfl
@[simp] theorem fin54 : (54 : Fin 65).val = 54 := rfl
@[simp] theorem fin55 : (55 : Fin 65).val = 55 := rfl
@[simp] theorem fin56 : (56 : Fin 65).val = 56 := rfl
@[simp] theorem fin57 : (57 : Fin 65).val = 57 := rfl
@[simp] theorem fin58 : (58 : Fin 65).val = 58 := rfl
@[simp] theorem fin59 : (59 : Fin 65).val = 59 := rfl
@[simp] theorem fin60 : (60 : Fin 65).val = 60 := rfl
@[simp] theorem fin61 : (61 : Fin 65).val = 61 := rfl
@[simp] theorem fin62 : (62 : Fin 65).val = 62 := rfl
@[simp] theorem fin63 : (63 : Fin 65).val = 63 := rfl
@[simp] theorem fin64 : (64 : Fin 65).val = 64 := rfl

def effect (i : Fin 65) (s : Cpu) : Cpu :=
  match i.val with
  | 0 => ((s.setFlags (Flags.sub .q s.regs.rsp 136 s.flags)).setReg .q .rsp (s.regs.rsp-136)).setRip (s.rip+7)
  | 1 => store s (s.regs.rsp+32) s.regs.rdi 5
  | 2 => store s (s.regs.rsp+40) s.regs.rsi 5
  | 3 => load s .r9 (s.regs.rsi) 3
  | 4 => (s.setReg .q .r10 184).setRip (s.rip+7)
  | 5 => multiplied s .r9 s.regs.r9 s.regs.r10 4
  | 6 => load s .r8 (s.regs.rdi+1328) 7
  | 7 => ((s.setFlags (Flags.add .q s.regs.r8 s.regs.r9 s.flags)).setReg .q .r8 (s.regs.r8+s.regs.r9)).setRip (s.rip+3)
  | 8 => store s (s.regs.rsp+48) s.regs.r8 5
  | 9 => ((s.setFlags (Flags.add .q s.regs.r8 s.regs.rdi s.flags)).setReg .q .r8 (s.regs.r8+s.regs.rdi)).setRip (s.rip+3)
  | 10 => (s.setReg .q .rcx 0).setRip (s.rip+7)
  | 11 => store s (s.regs.r8+168) s.regs.rcx 7
  | 12 => store s (s.regs.r8+176) s.regs.rcx 7
  | 13 => (s.setReg .q .rdx (s.regs.rsp+64)).setRip (s.rip+5)
  | 14 => callEffect (-3808) s
  | 15 => load s .rsi (s.regs.rsp+32) 5
  | 16 => load s .r9 (s.regs.rsi+1176) 7
  | 17 => (s.setReg .q .r10 48).setRip (s.rip+7)
  | 18 => multiplied s .r9 s.regs.r9 s.regs.r10 4
  | 19 => store s (s.regs.rsp+72) s.regs.r9 5
  | 20 => (s.setReg .q .rcx 0).setRip (s.rip+7)
  | 21 => store s (s.regs.rsp+80) s.regs.rcx 5
  | 22 => store s (s.regs.rsp+88) s.regs.r9 5
  | 23 => load s .r8 (s.regs.rsp+64) 5
  | 24 => ((s.setFlags (Flags.add .q s.regs.rsi s.regs.r8 s.flags)).setReg .q .rsi (s.regs.rsi+s.regs.r8)).setRip (s.rip+3)
  | 25 => (s.setReg .q .rdi (s.regs.rsp+72)).setRip (s.rip+5)
  | 26 => callEffect (-57135) s
  | 27 => load s .rdi (s.regs.rsp+32) 5
  | 28 => load s .r8 (s.regs.rsp+48) 5
  | 29 => ((s.setFlags (Flags.add .q s.regs.r8 s.regs.rdi s.flags)).setReg .q .r8 (s.regs.r8+s.regs.rdi)).setRip (s.rip+3)
  | 30 => load s .r9 (s.regs.r8+8) 4
  | 31 => (s.setReg .q .r10 1680).setRip (s.rip+7)
  | 32 => multiplied s .r9 s.regs.r9 s.regs.r10 4
  | 33 => load s .r8 (s.regs.rdi+1296) 7
  | 34 => ((s.setFlags (Flags.add .q s.regs.r8 s.regs.r9 s.flags)).setReg .q .r8 (s.regs.r8+s.regs.r9)).setRip (s.rip+3)
  | 35 => store s (s.regs.rsp+64) s.regs.r8 5
  | 36 => (s.setReg .q .rcx 2).setRip (s.rip+7)
  | 37 => store s (s.regs.rsp+72) s.regs.rcx 5
  | 38 => (s.setReg .q .rcx 0).setRip (s.rip+7)
  | 39 => store s (s.regs.rsp+80) s.regs.rcx 5
  | 40 => store s (s.regs.rsp+88) s.regs.rcx 5
  | 41 => load s .r8 (s.regs.rdi+1160) 7
  | 42 => load s .r9 (s.regs.rdi+1208) 7
  | 43 => ((s.setFlags (Flags.add .q s.regs.r8 s.regs.r9 s.flags)).setReg .q .r8 (s.regs.r8+s.regs.r9)).setRip (s.rip+3)
  | 44 => (s.setReg .q .rcx 1).setRip (s.rip+7)
  | 45 => ((s.setFlags (Flags.add .q s.regs.r8 s.regs.rcx s.flags)).setReg .q .r8 (s.regs.r8+s.regs.rcx)).setRip (s.rip+3)
  | 46 => store s (s.regs.rsp+96) s.regs.r8 5
  | 47 => (s.setReg .q .rsi (s.regs.rsp+64)).setRip (s.rip+5)
  | 48 => (s.setReg .q .rdx (s.regs.rsp+104)).setRip (s.rip+5)
  | 49 => callEffect (54538) s
  | 50 => load s .rcx (s.regs.rsp+104) 5
  | 51 => (s.undefBit.2.setFlags (Flags.logic .q s.regs.rcx s.undefBit.1 s.flags)).setRip (s.rip+3)
  | 52 => if Cc.eval .e s.flags then s.setRipChecked (s.rip+2+42) else s.setRip (s.rip+2)
  | 53 => load s .rdi (s.regs.rsp+32) 5
  | 54 => (s.setReg .q .rsi (s.regs.rsp+104)).setRip (s.rip+5)
  | 55 => (s.setReg .q .rdx (s.regs.rsp+112)).setRip (s.rip+5)
  | 56 => callEffect (-23540) s
  | 57 => load s .rdi (s.regs.rsp+32) 5
  | 58 => load s .r8 (s.regs.rsp+48) 5
  | 59 => ((s.setFlags (Flags.add .q s.regs.r8 s.regs.rdi s.flags)).setReg .q .r8 (s.regs.r8+s.regs.rdi)).setRip (s.rip+3)
  | 60 => load s .rcx (s.regs.rsp+112) 5
  | 61 => store s (s.regs.r8+80) s.regs.rcx 4
  | 62 => (s.setReg .q .rax 0).setRip (s.rip+7)
  | 63 => ((s.setFlags (Flags.add .q s.regs.rsp 136 s.flags)).setReg .q .rsp (s.regs.rsp+136)).setRip (s.rip+7)
  | _ => (s.setReg .q .rsp (s.regs.rsp+8)).setRip (s.mem.readSize .q s.regs.rsp)

set_option maxRecDepth 1000000
set_option maxHeartbeats 1500000

end Libp2p.GossipPeerUp.X86_64
