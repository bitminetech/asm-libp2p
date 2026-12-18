import Proofs.HandleX86_64Steps
import Proofs.OnStreamCloseX86_64Steps
import Proofs.VarintPutX86_64
import Models.ScoreDecayX86_64
import Proofs.ShellSizeX86_64Steps
import Proofs.ShellAddressX86_64Steps

namespace Libp2p.ScoreDecay.X86_64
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
  match i.val with
  | 0 => (s.push .q s.regs.rbx).setRip (s.rip+1)
  | 1 => (s.push .q s.regs.rbp).setRip (s.rip+1)
  | 2 => ((s.setFlags (Flags.sub .q s.regs.rsp 8 s.flags)).setReg .q .rsp (s.regs.rsp-8)).setRip (s.rip+4)
  | 3 => (s.setReg .q .r8 s.regs.rdi).setRip (s.rip+3)
  | 4 => load s .r9 (s.regs.r8+1328) 7
  | 5 => ((s.setFlags (Flags.add .q s.regs.r9 s.regs.r8 s.flags)).setReg .q .r9 (s.regs.r9+s.regs.r8)).setRip (s.rip+3)
  | 6 => load s .r10 (s.regs.r8+1336) 7
  | 7 => load s .rbp (s.regs.r8+1360) 7
  | 8 => ((s.setFlags (Flags.add .q s.regs.rbp s.regs.r8 s.flags)).setReg .q .rbp (s.regs.rbp+s.regs.r8)).setRip (s.rip+3)
  | 9 => (s.undefBit.2.setFlags (Flags.logic .q s.regs.r10 s.undefBit.1 s.flags)).setRip (s.rip+3)
  | 10 => if Cc.eval .e s.flags then s.setRipChecked (s.rip+6+245) else s.setRip (s.rip+6)
  | 11 => load s .rax (s.regs.r9) 3
  | 12 => shift s .shr .rax 32 (s.regs.rax >>> (32 : Nat))
  | 13 => (s.undefBit.2.setFlags (Flags.logic .q s.regs.rax s.undefBit.1 s.flags)).setRip (s.rip+3)
  | 14 => if Cc.eval .e s.flags then s.setRipChecked (s.rip+6+199) else s.setRip (s.rip+6)
  | 15 => load s .r11 (s.regs.r8+1344) 7
  | 16 => ((s.setFlags (Flags.add .q s.regs.r11 s.regs.r8 s.flags)).setReg .q .r11 (s.regs.r11+s.regs.r8)).setRip (s.rip+3)
  | 17 => load s .rbx (s.regs.r8+1352) 7
  | 18 => (s.undefBit.2.setFlags (Flags.logic .q s.regs.rbx s.undefBit.1 s.flags)).setRip (s.rip+3)
  | 19 => if Cc.eval .e s.flags then s.setRipChecked (s.rip+6+145) else s.setRip (s.rip+6)
  | 20 => load s .rax (s.regs.r11) 3
  | 21 => (s.undefBit.2.setFlags (Flags.logic .q s.regs.rax s.undefBit.1 s.flags)).setRip (s.rip+3)
  | 22 => if Cc.eval .e s.flags then s.setRipChecked (s.rip+2+117) else s.setRip (s.rip+2)
  | 23 => load s .rax (s.regs.r11+8) 4
  | 24 => ((s.undefBit.2.setFlags (Flags.logic .q (s.regs.rax &&& 2) s.undefBit.1 s.flags)).setReg .q .rax (s.regs.rax &&& 2)).setRip (s.rip+4)
  | 25 => (s.undefBit.2.setFlags (Flags.logic .q s.regs.rax s.undefBit.1 s.flags)).setRip (s.rip+3)
  | 26 => if Cc.eval .e s.flags then s.setRipChecked (s.rip+2+104) else s.setRip (s.rip+2)
  | 27 => load s .rax (s.regs.r8+920) 7
  | 28 => (s.undefBit.2.setFlags (Flags.logic .q s.regs.rax s.undefBit.1 s.flags)).setRip (s.rip+3)
  | 29 => if Cc.eval .e s.flags then s.setRipChecked (s.rip+2+92) else s.setRip (s.rip+2)
  | 30 => (s.setReg .q .rdi (s.regs.rbp+24)).setRip (s.rip+4)
  | 31 => (s.setReg .q .rsi (s.regs.r11+360)).setRip (s.rip+7)
  | 32 => (s.setReg .q .rdx (s.regs.r8+976)).setRip (s.rip+7)
  | 33 => callEffect (-207) s
  | 34 => (s.setReg .q .rdi (s.regs.rbp+32)).setRip (s.rip+4)
  | 35 => (s.setReg .q .rsi (s.regs.r11+384)).setRip (s.rip+7)
  | 36 => (s.setReg .q .rdx (s.regs.r8+976)).setRip (s.rip+7)
  | 37 => callEffect (-230) s
  | 38 => (s.setReg .q .rdi (s.regs.rbp+40)).setRip (s.rip+4)
  | 39 => (s.setReg .q .rsi (s.regs.r11+432)).setRip (s.rip+7)
  | 40 => (s.setReg .q .rdx (s.regs.r8+976)).setRip (s.rip+7)
  | 41 => callEffect (-253) s
  | 42 => (s.setReg .q .rdi (s.regs.rbp+48)).setRip (s.rip+4)
  | 43 => (s.setReg .q .rsi (s.regs.r11+448)).setRip (s.rip+7)
  | 44 => (s.setReg .q .rdx (s.regs.r8+976)).setRip (s.rip+7)
  | 45 => callEffect (-276) s
  | 46 => ((s.setFlags (Flags.add .q s.regs.r11 456 s.flags)).setReg .q .r11 (s.regs.r11+456)).setRip (s.rip+7)
  | 47 => ((s.setFlags (Flags.add .q s.regs.rbp 64 s.flags)).setReg .q .rbp (s.regs.rbp+64)).setRip (s.rip+4)
  | 48 => ((s.setFlags (Flags.sub .q s.regs.rbx 1 s.flags)).setReg .q .rbx (s.regs.rbx-1)).setRip (s.rip+4)
  | 49 => step instructions[49]! s
  | 50 => (s.setReg .q .rdi (s.regs.r9+128)).setRip (s.rip+7)
  | 51 => (s.setReg .q .rsi (s.regs.r8+1032)).setRip (s.rip+7)
  | 52 => (s.setReg .q .rdx (s.regs.r8+976)).setRip (s.rip+7)
  | 53 => callEffect (-322) s
  | 54 => s.setRipChecked (s.rip+2+(14))
  | 55 => load s .rax (s.regs.r8+1352) 7
  | 56 => shift s .shl .rax 6 (s.regs.rax <<< (6 : Nat))
  | 57 => ((s.setFlags (Flags.add .q s.regs.rbp s.regs.rax s.flags)).setReg .q .rbp (s.regs.rbp+s.regs.rax)).setRip (s.rip+3)
  | 58 => ((s.setFlags (Flags.add .q s.regs.r9 184 s.flags)).setReg .q .r9 (s.regs.r9+184)).setRip (s.rip+7)
  | 59 => ((s.setFlags (Flags.sub .q s.regs.r10 1 s.flags)).setReg .q .r10 (s.regs.r10-1)).setRip (s.rip+4)
  | 60 => step instructions[60]! s
  | 61 => zero s .rax 2
  | 62 => ((s.setFlags (Flags.add .q s.regs.rsp 8 s.flags)).setReg .q .rsp (s.regs.rsp+8)).setRip (s.rip+4)
  | 63 => ((s.setReg .q .rsp (s.regs.rsp+8)).setReg .q .rbp (s.mem.readSize .q s.regs.rsp)).setRip (s.rip+1)
  | 64 => ((s.setReg .q .rsp (s.regs.rsp+8)).setReg .q .rbx (s.mem.readSize .q s.regs.rsp)).setRip (s.rip+1)
  | _ => (s.setReg .q .rsp (s.regs.rsp+8)).setRip (s.mem.readSize .q s.regs.rsp)

set_option maxRecDepth 1000000
set_option maxHeartbeats 1500000

end Libp2p.ScoreDecay.X86_64
