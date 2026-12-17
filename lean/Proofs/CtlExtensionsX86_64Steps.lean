import Proofs.HandleX86_64Steps
import Proofs.VarintGetX86_64Payload
import Proofs.OnStreamCloseX86_64Steps
import Proofs.VarintPutX86_64
import Models.CtlExtensionsX86_64
import Proofs.ShellSizeX86_64Steps
import Proofs.ShellAddressX86_64Steps

namespace Libp2p.CtlExtensions.X86_64
open X86
set_option linter.unusedSimpArgs false

open OnStreamClose.X86_64 (cmp branch zero)

def load (s : Cpu) (d : GPR) (p n : Val) : Cpu :=
  (s.setReg .q d (s.mem.readSize .q p)).setRip (s.rip + n)

def store (s : Cpu) (p v n : Val) : Cpu :=
  ({s with mem := s.mem.writeSize .q p v} : Cpu).setRip (s.rip + n)

def shifted9 (s : Cpu) (amount : Nat) : Cpu :=
  let input := s.regs.get .r9
  let result := input <<< amount
  let updated := if amount = 0 then s else
    let (cf, first) := s.undefBit
    let (of, second) := first.undefBit
    let (af, third) := second.undefBit
    third.setFlags (Flags.shiftFlags .shl .q input result amount cf of af s.flags)
  (updated.setReg .q .r9 result).setRip (s.rip + 3)

theorem shift_r9 (s : Cpu) (running : s.ms = none) :
    step ⟨.shift .shl .q (.reg .r9) .cl, 3⟩ s =
      shifted9 s (Flags.shiftCount .q ((Value.trunc .b (s.regs.get .rcx)).setWidth 8)) := by
  simp [step, shifted9, Cpu.stopped, Op.lockIllegal, running, Cpu.readOperand, Cpu.writeOperand,
    Cpu.getReg]
  split <;> rfl

def shifted10 (s : Cpu) (amount : Nat) : Cpu :=
  let input := s.regs.get .r10
  let result := input <<< amount
  let updated := if amount = 0 then s else
    let (cf, first) := s.undefBit
    let (of, second) := first.undefBit
    let (af, third) := second.undefBit
    third.setFlags (Flags.shiftFlags .shl .q input result amount cf of af s.flags)
  (updated.setReg .q .r10 result).setRip (s.rip + 3)

theorem shift_r10 (s : Cpu) (running : s.ms = none) :
    step ⟨.shift .shl .q (.reg .r10) .cl, 3⟩ s =
      shifted10 s (Flags.shiftCount .q ((Value.trunc .b (s.regs.get .rcx)).setWidth 8)) := by
  simp [step, shifted10, Cpu.stopped, Op.lockIllegal, running, Cpu.readOperand, Cpu.writeOperand,
    Cpu.getReg]
  split <;> rfl

def back (s : Cpu) := s.setRipChecked (s.rip+2+18446744073709551560)

def restart (s : Cpu) := s.setRipChecked (s.rip+5+18446744073709551289)

def effect (i : Fin 105) (s : Cpu) : Cpu :=
  if i.val = 28 then back s else if i.val = 93 then restart s else match i.val with
  | 0 => load s .rax (s.regs.rsi+16) 4
  | 1 => ((s.undefBit.2.setFlags (Flags.logic .q (s.regs.rax &&& 48) s.undefBit.1 s.flags)).setReg .q .rax (s.regs.rax &&& 48)).setRip (s.rip+4)
  | 2 => (s.setFlags (Flags.sub .q s.regs.rax 0 s.flags)).setRip (s.rip+4)
  | 3 => if Cc.eval .ne s.flags then s.setRipChecked (s.rip+6+398) else s.setRip (s.rip+6)
  | 4 => (s.setReg .q .rax 0).setRip (s.rip+7)
  | 5 => load s .r9 (s.regs.rsi) 3
  | 6 => ((s.setFlags (Flags.add .q s.regs.rdi s.regs.r9 s.flags)).setReg .q .rdi (s.regs.rdi+s.regs.r9)).setRip (s.rip+3)
  | 7 => load s .r10 (s.regs.rsi+8) 4
  | 8 => (s.setReg .q .rdx 0).setRip (s.rip+7)
  | 9 => (s.setReg .q .r11 0).setRip (s.rip+7)
  | 10 => (s.setFlags (Flags.sub .q s.regs.r10 0 s.flags)).setRip (s.rip+4)
  | 11 => if Cc.eval .e s.flags then s.setRipChecked (s.rip+6+261) else s.setRip (s.rip+6)
  | 12 => (s.setReg .q .rcx 0).setRip (s.rip+7)
  | 13 => (s.setReg .q .r8 0).setRip (s.rip+7)
  | 14 => (s.setFlags (Flags.sub .q s.regs.rdx s.regs.r10 s.flags)).setRip (s.rip+3)
  | 15 => if Cc.eval .ae s.flags then s.setRipChecked (s.rip+6+229) else s.setRip (s.rip+6)
  | 16 => (s.setReg .d .r9 (Value.zext .b (s.mem.readSize .b (s.regs.rdi+s.regs.rdx)))).setRip (s.rip+5)
  | 17 => ((s.setFlags (Flags.add .q s.regs.rdx 1 s.flags)).setReg .q .rdx (s.regs.rdx+1)).setRip (s.rip+4)
  | 18 => (s.setFlags (Flags.sub .q s.regs.rcx 63 s.flags)).setRip (s.rip+4)
  | 19 => if Cc.eval .e s.flags then s.setRipChecked (s.rip+2+32) else s.setRip (s.rip+2)
  | 20 => (s.setReg .q .r10 s.regs.r9).setRip (s.rip+3)
  | 21 => ((s.undefBit.2.setFlags (Flags.logic .q (s.regs.r10 &&& 127) s.undefBit.1 s.flags)).setReg .q .r10 (s.regs.r10 &&& 127)).setRip (s.rip+4)
  | 22 => shifted10 s (VarintGet.X86_64.shiftAmount s)
  | 23 => ((s.setFlags (Flags.add .q s.regs.r8 s.regs.r10 s.flags)).setReg .q .r8 (s.regs.r8+s.regs.r10)).setRip (s.rip+3)
  | 24 => load s .r10 (s.regs.rsi+8) 4
  | 25 => (s.setFlags (Flags.sub .q s.regs.r9 128 s.flags)).setRip (s.rip+7)
  | 26 => if Cc.eval .b s.flags then s.setRipChecked (s.rip+2+16) else s.setRip (s.rip+2)
  | 27 => ((s.setFlags (Flags.add .q s.regs.rcx 7 s.flags)).setReg .q .rcx (s.regs.rcx+7)).setRip (s.rip+4)
  | 29 => (s.setFlags (Flags.sub .q s.regs.r9 0 s.flags)).setRip (s.rip+4)
  | 30 => if Cc.eval .ne s.flags then s.setRipChecked (s.rip+6+172) else s.setRip (s.rip+6)
  | 31 => (s.setFlags (Flags.sub .q s.regs.r11 0 s.flags)).setRip (s.rip+4)
  | 32 => if Cc.eval .ne s.flags then s.setRipChecked (s.rip+2+118) else s.setRip (s.rip+2)
  | 33 => (s.setFlags (Flags.sub .q s.regs.r8 8 s.flags)).setRip (s.rip+4)
  | 34 => if Cc.eval .b s.flags then s.setRipChecked (s.rip+6+156) else s.setRip (s.rip+6)
  | 35 => (s.setReg .q .r11 s.regs.r8).setRip (s.rip+3)
  | 36 => (s.setReg .q .r9 s.regs.r8).setRip (s.rip+3)
  | 37 => ((s.undefBit.2.setFlags (Flags.logic .q (s.regs.r9 &&& 7) s.undefBit.1 s.flags)).setReg .q .r9 (s.regs.r9 &&& 7)).setRip (s.rip+4)
  | 38 => (s.setFlags (Flags.sub .q s.regs.r9 0 s.flags)).setRip (s.rip+4)
  | 39 => if Cc.eval .e s.flags then s.setRipChecked (s.rip+2+18446744073709551504) else s.setRip (s.rip+2)
  | 40 => (s.setFlags (Flags.sub .q s.regs.r9 2 s.flags)).setRip (s.rip+4)
  | 41 => if Cc.eval .e s.flags then s.setRipChecked (s.rip+2+18446744073709551498) else s.setRip (s.rip+2)
  | 42 => (s.setFlags (Flags.sub .q s.regs.r9 1 s.flags)).setRip (s.rip+4)
  | 43 => if Cc.eval .e s.flags then s.setRipChecked (s.rip+2+24) else s.setRip (s.rip+2)
  | 44 => (s.setFlags (Flags.sub .q s.regs.r9 5 s.flags)).setRip (s.rip+4)
  | 45 => if Cc.eval .ne s.flags then s.setRipChecked (s.rip+2+122) else s.setRip (s.rip+2)
  | 46 => ((s.setFlags (Flags.sub .q s.regs.r10 s.regs.rdx s.flags)).setReg .q .r10 (s.regs.r10-s.regs.rdx)).setRip (s.rip+3)
  | 47 => (s.setFlags (Flags.sub .q s.regs.r10 4 s.flags)).setRip (s.rip+4)
  | 48 => if Cc.eval .b s.flags then s.setRipChecked (s.rip+2+113) else s.setRip (s.rip+2)
  | 49 => (s.setReg .q .r10 32).setRip (s.rip+7)
  | 50 => s.setRipChecked (s.rip+2+16)
  | 51 => ((s.setFlags (Flags.sub .q s.regs.r10 s.regs.rdx s.flags)).setReg .q .r10 (s.regs.r10-s.regs.rdx)).setRip (s.rip+3)
  | 52 => (s.setFlags (Flags.sub .q s.regs.r10 8 s.flags)).setRip (s.rip+4)
  | 53 => if Cc.eval .b s.flags then s.setRipChecked (s.rip+2+95) else s.setRip (s.rip+2)
  | 54 => (s.setReg .q .r10 64).setRip (s.rip+7)
  | 55 => (s.setReg .q .r8 0).setRip (s.rip+7)
  | 56 => (s.setReg .q .rcx 0).setRip (s.rip+7)
  | 57 => (s.setReg .d .r9 (Value.zext .b (s.mem.readSize .b (s.regs.rdi+s.regs.rdx)))).setRip (s.rip+5)
  | 58 => shifted9 s (VarintGet.X86_64.shiftAmount s)
  | 59 => ((s.setFlags (Flags.add .q s.regs.r8 s.regs.r9 s.flags)).setReg .q .r8 (s.regs.r8+s.regs.r9)).setRip (s.rip+3)
  | 60 => ((s.setFlags (Flags.add .q s.regs.rdx 1 s.flags)).setReg .q .rdx (s.regs.rdx+1)).setRip (s.rip+4)
  | 61 => ((s.setFlags (Flags.add .q s.regs.rcx 8 s.flags)).setReg .q .rcx (s.regs.rcx+8)).setRip (s.rip+4)
  | 62 => (s.setFlags (Flags.sub .q s.regs.rcx s.regs.r10 s.flags)).setRip (s.rip+3)
  | 63 => if Cc.eval .ne s.flags then s.setRipChecked (s.rip+2+18446744073709551592) else s.setRip (s.rip+2)
  | 64 => s.setRipChecked (s.rip+2+29)
  | 65 => (s.setReg .q .r9 s.regs.r11).setRip (s.rip+3)
  | 66 => ((s.undefBit.2.setFlags (Flags.logic .q (s.regs.r9 &&& 7) s.undefBit.1 s.flags)).setReg .q .r9 (s.regs.r9 &&& 7)).setRip (s.rip+4)
  | 67 => (s.setFlags (Flags.sub .q s.regs.r9 0 s.flags)).setRip (s.rip+4)
  | 68 => if Cc.eval .e s.flags then s.setRipChecked (s.rip+2+16) else s.setRip (s.rip+2)
  | 69 => ((s.setFlags (Flags.sub .q s.regs.r10 s.regs.rdx s.flags)).setReg .q .r10 (s.regs.r10-s.regs.rdx)).setRip (s.rip+3)
  | 70 => (s.setFlags (Flags.sub .q s.regs.r10 s.regs.r8 s.flags)).setRip (s.rip+3)
  | 71 => if Cc.eval .b s.flags then s.setRipChecked (s.rip+2+27) else s.setRip (s.rip+2)
  | 72 => (s.setReg .q .rcx s.regs.rdx).setRip (s.rip+3)
  | 73 => ((s.setFlags (Flags.add .q s.regs.rdx s.regs.r8 s.flags)).setReg .q .rdx (s.regs.rdx+s.regs.r8)).setRip (s.rip+3)
  | 74 => s.setRipChecked (s.rip+2+10)
  | 75 => (s.setReg .q .rcx s.regs.r8).setRip (s.rip+3)
  | 76 => (s.setReg .q .r8 0).setRip (s.rip+7)
  | 77 => (s.setReg .q .r10 1).setRip (s.rip+7)
  | 78 => s.setRipChecked (s.rip+2+44)
  | 79 => (s.setReg .q .r10 (-1)).setRip (s.rip+7)
  | 80 => s.setRipChecked (s.rip+2+7)
  | 81 => (s.setReg .q .r10 0).setRip (s.rip+7)
  | 82 => (s.setReg .q .r11 0).setRip (s.rip+7)
  | 83 => (s.setReg .q .rcx 0).setRip (s.rip+7)
  | 84 => (s.setReg .q .r8 0).setRip (s.rip+7)
  | 85 => (s.setReg .q .rdx 0).setRip (s.rip+7)
  | 86 => (s.setFlags (Flags.sub .q s.regs.r10 1 s.flags)).setRip (s.rip+4)
  | 87 => if Cc.eval .ne s.flags then s.setRipChecked (s.rip+2+25) else s.setRip (s.rip+2)
  | 88 => (s.setFlags (Flags.sub .q s.regs.r11 80 s.flags)).setRip (s.rip+4)
  | 89 => if Cc.eval .ne s.flags then s.setRipChecked (s.rip+2+3) else s.setRip (s.rip+2)
  | 90 => (s.setReg .q .rax s.regs.rcx).setRip (s.rip+3)
  | 91 => load s .r10 (s.regs.rsi+8) 4
  | 92 => (s.setReg .q .r11 0).setRip (s.rip+7)
  | 94 => load s .r9 (s.regs.rsi+16) 4
  | 95 => (s.setFlags (Flags.sub .q s.regs.rax 0 s.flags)).setRip (s.rip+4)
  | 96 => if Cc.eval .e s.flags then s.setRipChecked (s.rip+2+4) else s.setRip (s.rip+2)
  | 97 => ((s.undefBit.2.setFlags (Flags.logic .q (s.regs.r9 ||| 64) s.undefBit.1 s.flags)).setReg .q .r9 (s.regs.r9 ||| 64)).setRip (s.rip+4)
  | 98 => ((s.undefBit.2.setFlags (Flags.logic .q (s.regs.r9 ||| 32) s.undefBit.1 s.flags)).setReg .q .r9 (s.regs.r9 ||| 32)).setRip (s.rip+4)
  | 99 => store s (s.regs.rsi+16) s.regs.r9 4
  | 100 => (s.setReg .q .rax 0).setRip (s.rip+7)
  | 101 => (s.setReg .q .rsp (s.regs.rsp+8)).setRip (s.mem.readSize .q s.regs.rsp)
  | 102 => (s.setReg .q .rdi s.regs.rsi).setRip (s.rip+3)
  | 103 => ((s.setFlags (Flags.add .q s.regs.rdi 32 s.flags)).setReg .q .rdi (s.regs.rdi+32)).setRip (s.rip+4)
  | 104 => ((s.setFlags (Flags.add .q s.regs.rsi 24 s.flags)).setReg .q .rsi (s.regs.rsi+24)).setRip (s.rip+4)
  | _ => s

set_option maxRecDepth 1000000
set_option maxHeartbeats 1500000

@[local simp] theorem num0 : (0 : Fin 105).val = 0 := rfl
@[local simp] theorem num1 : (1 : Fin 105).val = 1 := rfl
@[local simp] theorem num2 : (2 : Fin 105).val = 2 := rfl
@[local simp] theorem num3 : (3 : Fin 105).val = 3 := rfl
@[local simp] theorem num4 : (4 : Fin 105).val = 4 := rfl
@[local simp] theorem num5 : (5 : Fin 105).val = 5 := rfl
@[local simp] theorem num6 : (6 : Fin 105).val = 6 := rfl
@[local simp] theorem num7 : (7 : Fin 105).val = 7 := rfl
@[local simp] theorem num8 : (8 : Fin 105).val = 8 := rfl
@[local simp] theorem num9 : (9 : Fin 105).val = 9 := rfl
@[local simp] theorem num10 : (10 : Fin 105).val = 10 := rfl
@[local simp] theorem num11 : (11 : Fin 105).val = 11 := rfl
@[local simp] theorem num12 : (12 : Fin 105).val = 12 := rfl
@[local simp] theorem num13 : (13 : Fin 105).val = 13 := rfl
@[local simp] theorem num14 : (14 : Fin 105).val = 14 := rfl
@[local simp] theorem num15 : (15 : Fin 105).val = 15 := rfl
@[local simp] theorem num16 : (16 : Fin 105).val = 16 := rfl
@[local simp] theorem num17 : (17 : Fin 105).val = 17 := rfl
@[local simp] theorem num18 : (18 : Fin 105).val = 18 := rfl
@[local simp] theorem num19 : (19 : Fin 105).val = 19 := rfl
@[local simp] theorem num20 : (20 : Fin 105).val = 20 := rfl
@[local simp] theorem num21 : (21 : Fin 105).val = 21 := rfl
@[local simp] theorem num22 : (22 : Fin 105).val = 22 := rfl
@[local simp] theorem num23 : (23 : Fin 105).val = 23 := rfl
@[local simp] theorem num24 : (24 : Fin 105).val = 24 := rfl
@[local simp] theorem num25 : (25 : Fin 105).val = 25 := rfl
@[local simp] theorem num26 : (26 : Fin 105).val = 26 := rfl
@[local simp] theorem num27 : (27 : Fin 105).val = 27 := rfl
@[local simp] theorem num28 : (28 : Fin 105).val = 28 := rfl
@[local simp] theorem num29 : (29 : Fin 105).val = 29 := rfl
@[local simp] theorem num30 : (30 : Fin 105).val = 30 := rfl
@[local simp] theorem num31 : (31 : Fin 105).val = 31 := rfl
@[local simp] theorem num32 : (32 : Fin 105).val = 32 := rfl
@[local simp] theorem num33 : (33 : Fin 105).val = 33 := rfl
@[local simp] theorem num34 : (34 : Fin 105).val = 34 := rfl
@[local simp] theorem num35 : (35 : Fin 105).val = 35 := rfl
@[local simp] theorem num36 : (36 : Fin 105).val = 36 := rfl
@[local simp] theorem num37 : (37 : Fin 105).val = 37 := rfl
@[local simp] theorem num38 : (38 : Fin 105).val = 38 := rfl
@[local simp] theorem num39 : (39 : Fin 105).val = 39 := rfl
@[local simp] theorem num40 : (40 : Fin 105).val = 40 := rfl
@[local simp] theorem num41 : (41 : Fin 105).val = 41 := rfl
@[local simp] theorem num42 : (42 : Fin 105).val = 42 := rfl
@[local simp] theorem num43 : (43 : Fin 105).val = 43 := rfl
@[local simp] theorem num44 : (44 : Fin 105).val = 44 := rfl
@[local simp] theorem num45 : (45 : Fin 105).val = 45 := rfl
@[local simp] theorem num46 : (46 : Fin 105).val = 46 := rfl
@[local simp] theorem num47 : (47 : Fin 105).val = 47 := rfl
@[local simp] theorem num48 : (48 : Fin 105).val = 48 := rfl
@[local simp] theorem num49 : (49 : Fin 105).val = 49 := rfl
@[local simp] theorem num50 : (50 : Fin 105).val = 50 := rfl
@[local simp] theorem num51 : (51 : Fin 105).val = 51 := rfl
@[local simp] theorem num52 : (52 : Fin 105).val = 52 := rfl
@[local simp] theorem num53 : (53 : Fin 105).val = 53 := rfl
@[local simp] theorem num54 : (54 : Fin 105).val = 54 := rfl
@[local simp] theorem num55 : (55 : Fin 105).val = 55 := rfl
@[local simp] theorem num56 : (56 : Fin 105).val = 56 := rfl
@[local simp] theorem num57 : (57 : Fin 105).val = 57 := rfl
@[local simp] theorem num58 : (58 : Fin 105).val = 58 := rfl
@[local simp] theorem num59 : (59 : Fin 105).val = 59 := rfl
@[local simp] theorem num60 : (60 : Fin 105).val = 60 := rfl
@[local simp] theorem num61 : (61 : Fin 105).val = 61 := rfl
@[local simp] theorem num62 : (62 : Fin 105).val = 62 := rfl
@[local simp] theorem num63 : (63 : Fin 105).val = 63 := rfl
@[local simp] theorem num64 : (64 : Fin 105).val = 64 := rfl
@[local simp] theorem num65 : (65 : Fin 105).val = 65 := rfl
@[local simp] theorem num66 : (66 : Fin 105).val = 66 := rfl
@[local simp] theorem num67 : (67 : Fin 105).val = 67 := rfl
@[local simp] theorem num68 : (68 : Fin 105).val = 68 := rfl
@[local simp] theorem num69 : (69 : Fin 105).val = 69 := rfl
@[local simp] theorem num70 : (70 : Fin 105).val = 70 := rfl
@[local simp] theorem num71 : (71 : Fin 105).val = 71 := rfl
@[local simp] theorem num72 : (72 : Fin 105).val = 72 := rfl
@[local simp] theorem num73 : (73 : Fin 105).val = 73 := rfl
@[local simp] theorem num74 : (74 : Fin 105).val = 74 := rfl
@[local simp] theorem num75 : (75 : Fin 105).val = 75 := rfl
@[local simp] theorem num76 : (76 : Fin 105).val = 76 := rfl
@[local simp] theorem num77 : (77 : Fin 105).val = 77 := rfl
@[local simp] theorem num78 : (78 : Fin 105).val = 78 := rfl
@[local simp] theorem num79 : (79 : Fin 105).val = 79 := rfl
@[local simp] theorem num80 : (80 : Fin 105).val = 80 := rfl
@[local simp] theorem num81 : (81 : Fin 105).val = 81 := rfl
@[local simp] theorem num82 : (82 : Fin 105).val = 82 := rfl
@[local simp] theorem num83 : (83 : Fin 105).val = 83 := rfl
@[local simp] theorem num84 : (84 : Fin 105).val = 84 := rfl
@[local simp] theorem num85 : (85 : Fin 105).val = 85 := rfl
@[local simp] theorem num86 : (86 : Fin 105).val = 86 := rfl
@[local simp] theorem num87 : (87 : Fin 105).val = 87 := rfl
@[local simp] theorem num88 : (88 : Fin 105).val = 88 := rfl
@[local simp] theorem num89 : (89 : Fin 105).val = 89 := rfl
@[local simp] theorem num90 : (90 : Fin 105).val = 90 := rfl
@[local simp] theorem num91 : (91 : Fin 105).val = 91 := rfl
@[local simp] theorem num92 : (92 : Fin 105).val = 92 := rfl
@[local simp] theorem num93 : (93 : Fin 105).val = 93 := rfl
@[local simp] theorem num94 : (94 : Fin 105).val = 94 := rfl
@[local simp] theorem num95 : (95 : Fin 105).val = 95 := rfl
@[local simp] theorem num96 : (96 : Fin 105).val = 96 := rfl
@[local simp] theorem num97 : (97 : Fin 105).val = 97 := rfl
@[local simp] theorem num98 : (98 : Fin 105).val = 98 := rfl
@[local simp] theorem num99 : (99 : Fin 105).val = 99 := rfl
@[local simp] theorem num100 : (100 : Fin 105).val = 100 := rfl
@[local simp] theorem num101 : (101 : Fin 105).val = 101 := rfl
@[local simp] theorem num102 : (102 : Fin 105).val = 102 := rfl
@[local simp] theorem num103 : (103 : Fin 105).val = 103 := rfl
@[local simp] theorem num104 : (104 : Fin 105).val = 104 := rfl

private theorem widthMask : 18446744073709551615#64 = BitVec.allOnes 64 := by decide

local macro "solveStep " run:term : tactic => `(tactic| (have live := $run; simp [X86.step, Cpu.stopped, live, Op.lockIllegal, Operand.locked, wellFormed2,
    Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.readMem, Ea.addr, Ea.offset,
    Regs.get, effect, load, store,  zero, cmp, Cpu.push, Cpu.setRip, Cpu.writeMem,
    Flags.addResult, Flags.subResult, BitVec.zero_sub, Value.trunc, Size.mask,
    BitVec.and_allOnes, Value.signExt, BitVec.signExtend_eq, Scale.toVal, BitVec.mul_comm,
    BitVec.add_assoc]
    <;> try simp only [widthMask, BitVec.and_allOnes, BitVec.xor_self, BitVec.and_self, and_self, true_and]))

theorem instructionEffect0 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[0]! s = effect 0 s := by
  change step ⟨.mov .q (.reg .rax) (.mem {base := some .rsi, disp := 16}), 4⟩ s = _
  solveStep running

theorem instructionEffect1 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[1]! s = effect 1 s := by
  change step ⟨.bin .and .q (.reg .rax) (.imm 48), 4⟩ s = _
  solveStep running

theorem instructionEffect2 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[2]! s = effect 2 s := by
  change step ⟨.bin .cmp .q (.reg .rax) (.imm 0), 4⟩ s = _
  solveStep running

theorem instructionEffect3 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[3]! s = effect 3 s := by
  change step ⟨.jcc .ne (398), 6⟩ s = _
  rw [ShellSize.X86_64.conditional_branch _ _ _ _ running]; rfl

theorem instructionEffect4 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[4]! s = effect 4 s := by
  change step ⟨.mov .q (.reg .rax) (.imm 0), 7⟩ s = _
  solveStep running

theorem instructionEffect5 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[5]! s = effect 5 s := by
  change step ⟨.mov .q (.reg .r9) (.mem {base := some .rsi}), 3⟩ s = _
  solveStep running

theorem instructionEffect6 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[6]! s = effect 6 s := by
  change step ⟨.bin .add .q (.reg .rdi) (.reg .r9), 3⟩ s = _
  solveStep running

theorem instructionEffect7 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[7]! s = effect 7 s := by
  change step ⟨.mov .q (.reg .r10) (.mem {base := some .rsi, disp := 8}), 4⟩ s = _
  solveStep running

theorem instructionEffect8 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[8]! s = effect 8 s := by
  change step ⟨.mov .q (.reg .rdx) (.imm 0), 7⟩ s = _
  solveStep running

theorem instructionEffect9 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[9]! s = effect 9 s := by
  change step ⟨.mov .q (.reg .r11) (.imm 0), 7⟩ s = _
  solveStep running

theorem instructionEffect10 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[10]! s = effect 10 s := by
  change step ⟨.bin .cmp .q (.reg .r10) (.imm 0), 4⟩ s = _
  solveStep running

theorem instructionEffect11 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[11]! s = effect 11 s := by
  change step ⟨.jcc .e (261), 6⟩ s = _
  rw [ShellSize.X86_64.conditional_branch _ _ _ _ running]; rfl

theorem instructionEffect12 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[12]! s = effect 12 s := by
  change step ⟨.mov .q (.reg .rcx) (.imm 0), 7⟩ s = _
  solveStep running

theorem instructionEffect13 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[13]! s = effect 13 s := by
  change step ⟨.mov .q (.reg .r8) (.imm 0), 7⟩ s = _
  solveStep running

theorem instructionEffect14 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[14]! s = effect 14 s := by
  change step ⟨.bin .cmp .q (.reg .rdx) (.reg .r10), 3⟩ s = _
  solveStep running

theorem instructionEffect15 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[15]! s = effect 15 s := by
  change step ⟨.jcc .ae (229), 6⟩ s = _
  rw [ShellSize.X86_64.conditional_branch _ _ _ _ running]; rfl

theorem instructionEffect16 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[16]! s = effect 16 s := by
  change step ⟨.movx .zero .d .b .r9 (.mem {base := some .rdi, index := some .rdx}), 5⟩ s = _
  solveStep running

theorem instructionEffect17 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[17]! s = effect 17 s := by
  change step ⟨.bin .add .q (.reg .rdx) (.imm 1), 4⟩ s = _
  solveStep running

theorem instructionEffect18 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[18]! s = effect 18 s := by
  change step ⟨.bin .cmp .q (.reg .rcx) (.imm 63), 4⟩ s = _
  solveStep running

theorem instructionEffect19 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[19]! s = effect 19 s := by
  change step ⟨.jcc .e (32), 2⟩ s = _
  rw [ShellSize.X86_64.conditional_branch _ _ _ _ running]; rfl

theorem instructionEffect20 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[20]! s = effect 20 s := by
  change step ⟨.mov .q (.reg .r10) (.reg .r9), 3⟩ s = _
  solveStep running

theorem instructionEffect21 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[21]! s = effect 21 s := by
  change step ⟨.bin .and .q (.reg .r10) (.imm 127), 4⟩ s = _
  solveStep running

theorem instructionEffect22 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[22]! s = effect 22 s := by
  change step ⟨.shift .shl .q (.reg .r10) .cl, 3⟩ s = _
  exact shift_r10 s running

theorem instructionEffect23 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[23]! s = effect 23 s := by
  change step ⟨.bin .add .q (.reg .r8) (.reg .r10), 3⟩ s = _
  solveStep running

theorem instructionEffect24 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[24]! s = effect 24 s := by
  change step ⟨.mov .q (.reg .r10) (.mem {base := some .rsi, disp := 8}), 4⟩ s = _
  solveStep running

theorem instructionEffect25 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[25]! s = effect 25 s := by
  change step ⟨.bin .cmp .q (.reg .r9) (.imm 128), 7⟩ s = _
  solveStep running

theorem instructionEffect26 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[26]! s = effect 26 s := by
  change step ⟨.jcc .b (16), 2⟩ s = _
  rw [ShellSize.X86_64.conditional_branch _ _ _ _ running]; rfl

theorem instructionEffect27 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[27]! s = effect 27 s := by
  change step ⟨.bin .add .q (.reg .rcx) (.imm 7), 4⟩ s = _
  solveStep running

private theorem backOp : instructions[28]! = ⟨.jmp (.rel (-56)), 2⟩ := by decide +kernel

private theorem backEffect (s : Cpu) : effect 28 s = back s := by simp [effect]

private theorem shortJump (s : Cpu) (running : s.ms = none) :
    X86.step ⟨.jmp (.rel (-56)), 2⟩ s = back s := by
  exact VarintGet.X86_64.jump_relative s (-56) 2 running

theorem instructionEffect28 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[28]! s = effect 28 s := by
  rw [backOp,backEffect]
  exact shortJump s running

theorem instructionEffect29 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[29]! s = effect 29 s := by
  change step ⟨.bin .cmp .q (.reg .r9) (.imm 0), 4⟩ s = _
  solveStep running

theorem instructionEffect30 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[30]! s = effect 30 s := by
  change step ⟨.jcc .ne (172), 6⟩ s = _
  rw [ShellSize.X86_64.conditional_branch _ _ _ _ running]; rfl

theorem instructionEffect31 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[31]! s = effect 31 s := by
  change step ⟨.bin .cmp .q (.reg .r11) (.imm 0), 4⟩ s = _
  solveStep running

theorem instructionEffect32 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[32]! s = effect 32 s := by
  change step ⟨.jcc .ne (118), 2⟩ s = _
  rw [ShellSize.X86_64.conditional_branch _ _ _ _ running]; rfl

theorem instructionEffect33 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[33]! s = effect 33 s := by
  change step ⟨.bin .cmp .q (.reg .r8) (.imm 8), 4⟩ s = _
  solveStep running

theorem instructionEffect34 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[34]! s = effect 34 s := by
  change step ⟨.jcc .b (156), 6⟩ s = _
  rw [ShellSize.X86_64.conditional_branch _ _ _ _ running]; rfl

theorem instructionEffect35 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[35]! s = effect 35 s := by
  change step ⟨.mov .q (.reg .r11) (.reg .r8), 3⟩ s = _
  solveStep running

theorem instructionEffect36 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[36]! s = effect 36 s := by
  change step ⟨.mov .q (.reg .r9) (.reg .r8), 3⟩ s = _
  solveStep running

theorem instructionEffect37 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[37]! s = effect 37 s := by
  change step ⟨.bin .and .q (.reg .r9) (.imm 7), 4⟩ s = _
  solveStep running

theorem instructionEffect38 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[38]! s = effect 38 s := by
  change step ⟨.bin .cmp .q (.reg .r9) (.imm 0), 4⟩ s = _
  solveStep running

theorem instructionEffect39 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[39]! s = effect 39 s := by
  change step ⟨.jcc .e (-112), 2⟩ s = _
  rw [ShellSize.X86_64.conditional_branch _ _ _ _ running]; rfl

theorem instructionEffect40 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[40]! s = effect 40 s := by
  change step ⟨.bin .cmp .q (.reg .r9) (.imm 2), 4⟩ s = _
  solveStep running

theorem instructionEffect41 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[41]! s = effect 41 s := by
  change step ⟨.jcc .e (-118), 2⟩ s = _
  rw [ShellSize.X86_64.conditional_branch _ _ _ _ running]; rfl

theorem instructionEffect42 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[42]! s = effect 42 s := by
  change step ⟨.bin .cmp .q (.reg .r9) (.imm 1), 4⟩ s = _
  solveStep running

theorem instructionEffect43 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[43]! s = effect 43 s := by
  change step ⟨.jcc .e (24), 2⟩ s = _
  rw [ShellSize.X86_64.conditional_branch _ _ _ _ running]; rfl

theorem instructionEffect44 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[44]! s = effect 44 s := by
  change step ⟨.bin .cmp .q (.reg .r9) (.imm 5), 4⟩ s = _
  solveStep running

theorem instructionEffect45 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[45]! s = effect 45 s := by
  change step ⟨.jcc .ne (122), 2⟩ s = _
  rw [ShellSize.X86_64.conditional_branch _ _ _ _ running]; rfl

theorem instructionEffect46 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[46]! s = effect 46 s := by
  change step ⟨.bin .sub .q (.reg .r10) (.reg .rdx), 3⟩ s = _
  solveStep running

theorem instructionEffect47 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[47]! s = effect 47 s := by
  change step ⟨.bin .cmp .q (.reg .r10) (.imm 4), 4⟩ s = _
  solveStep running

theorem instructionEffect48 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[48]! s = effect 48 s := by
  change step ⟨.jcc .b (113), 2⟩ s = _
  rw [ShellSize.X86_64.conditional_branch _ _ _ _ running]; rfl

theorem instructionEffect49 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[49]! s = effect 49 s := by
  change step ⟨.mov .q (.reg .r10) (.imm 32), 7⟩ s = _
  solveStep running

theorem instructionEffect50 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[50]! s = effect 50 s := by
  change step ⟨.jmp (.rel (16)), 2⟩ s = _
  rw [VarintGet.X86_64.jump_relative _ _ _ running]; rfl

theorem instructionEffect51 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[51]! s = effect 51 s := by
  change step ⟨.bin .sub .q (.reg .r10) (.reg .rdx), 3⟩ s = _
  solveStep running

theorem instructionEffect52 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[52]! s = effect 52 s := by
  change step ⟨.bin .cmp .q (.reg .r10) (.imm 8), 4⟩ s = _
  solveStep running

theorem instructionEffect53 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[53]! s = effect 53 s := by
  change step ⟨.jcc .b (95), 2⟩ s = _
  rw [ShellSize.X86_64.conditional_branch _ _ _ _ running]; rfl

theorem instructionEffect54 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[54]! s = effect 54 s := by
  change step ⟨.mov .q (.reg .r10) (.imm 64), 7⟩ s = _
  solveStep running

theorem instructionEffect55 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[55]! s = effect 55 s := by
  change step ⟨.mov .q (.reg .r8) (.imm 0), 7⟩ s = _
  solveStep running

theorem instructionEffect56 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[56]! s = effect 56 s := by
  change step ⟨.mov .q (.reg .rcx) (.imm 0), 7⟩ s = _
  solveStep running

theorem instructionEffect57 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[57]! s = effect 57 s := by
  change step ⟨.movx .zero .d .b .r9 (.mem {base := some .rdi, index := some .rdx}), 5⟩ s = _
  solveStep running

theorem instructionEffect58 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[58]! s = effect 58 s := by
  change step ⟨.shift .shl .q (.reg .r9) .cl, 3⟩ s = _
  exact shift_r9 s running

theorem instructionEffect59 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[59]! s = effect 59 s := by
  change step ⟨.bin .add .q (.reg .r8) (.reg .r9), 3⟩ s = _
  solveStep running

theorem instructionEffect60 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[60]! s = effect 60 s := by
  change step ⟨.bin .add .q (.reg .rdx) (.imm 1), 4⟩ s = _
  solveStep running

theorem instructionEffect61 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[61]! s = effect 61 s := by
  change step ⟨.bin .add .q (.reg .rcx) (.imm 8), 4⟩ s = _
  solveStep running

theorem instructionEffect62 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[62]! s = effect 62 s := by
  change step ⟨.bin .cmp .q (.reg .rcx) (.reg .r10), 3⟩ s = _
  solveStep running

theorem instructionEffect63 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[63]! s = effect 63 s := by
  change step ⟨.jcc .ne (-24), 2⟩ s = _
  rw [ShellSize.X86_64.conditional_branch _ _ _ _ running]; rfl

theorem instructionEffect64 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[64]! s = effect 64 s := by
  change step ⟨.jmp (.rel (29)), 2⟩ s = _
  rw [VarintGet.X86_64.jump_relative _ _ _ running]; rfl

theorem instructionEffect65 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[65]! s = effect 65 s := by
  change step ⟨.mov .q (.reg .r9) (.reg .r11), 3⟩ s = _
  solveStep running

theorem instructionEffect66 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[66]! s = effect 66 s := by
  change step ⟨.bin .and .q (.reg .r9) (.imm 7), 4⟩ s = _
  solveStep running

theorem instructionEffect67 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[67]! s = effect 67 s := by
  change step ⟨.bin .cmp .q (.reg .r9) (.imm 0), 4⟩ s = _
  solveStep running

theorem instructionEffect68 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[68]! s = effect 68 s := by
  change step ⟨.jcc .e (16), 2⟩ s = _
  rw [ShellSize.X86_64.conditional_branch _ _ _ _ running]; rfl

theorem instructionEffect69 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[69]! s = effect 69 s := by
  change step ⟨.bin .sub .q (.reg .r10) (.reg .rdx), 3⟩ s = _
  solveStep running

theorem instructionEffect70 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[70]! s = effect 70 s := by
  change step ⟨.bin .cmp .q (.reg .r10) (.reg .r8), 3⟩ s = _
  solveStep running

theorem instructionEffect71 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[71]! s = effect 71 s := by
  change step ⟨.jcc .b (27), 2⟩ s = _
  rw [ShellSize.X86_64.conditional_branch _ _ _ _ running]; rfl

theorem instructionEffect72 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[72]! s = effect 72 s := by
  change step ⟨.mov .q (.reg .rcx) (.reg .rdx), 3⟩ s = _
  solveStep running

theorem instructionEffect73 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[73]! s = effect 73 s := by
  change step ⟨.bin .add .q (.reg .rdx) (.reg .r8), 3⟩ s = _
  solveStep running

theorem instructionEffect74 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[74]! s = effect 74 s := by
  change step ⟨.jmp (.rel (10)), 2⟩ s = _
  rw [VarintGet.X86_64.jump_relative _ _ _ running]; rfl

theorem instructionEffect75 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[75]! s = effect 75 s := by
  change step ⟨.mov .q (.reg .rcx) (.reg .r8), 3⟩ s = _
  solveStep running

theorem instructionEffect76 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[76]! s = effect 76 s := by
  change step ⟨.mov .q (.reg .r8) (.imm 0), 7⟩ s = _
  solveStep running

theorem instructionEffect77 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[77]! s = effect 77 s := by
  change step ⟨.mov .q (.reg .r10) (.imm 1), 7⟩ s = _
  solveStep running

theorem instructionEffect78 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[78]! s = effect 78 s := by
  change step ⟨.jmp (.rel (44)), 2⟩ s = _
  rw [VarintGet.X86_64.jump_relative _ _ _ running]; rfl

theorem instructionEffect79 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[79]! s = effect 79 s := by
  change step ⟨.mov .q (.reg .r10) (.imm (-1)), 7⟩ s = _
  solveStep running

theorem instructionEffect80 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[80]! s = effect 80 s := by
  change step ⟨.jmp (.rel (7)), 2⟩ s = _
  rw [VarintGet.X86_64.jump_relative _ _ _ running]; rfl

theorem instructionEffect81 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[81]! s = effect 81 s := by
  change step ⟨.mov .q (.reg .r10) (.imm 0), 7⟩ s = _
  solveStep running

theorem instructionEffect82 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[82]! s = effect 82 s := by
  change step ⟨.mov .q (.reg .r11) (.imm 0), 7⟩ s = _
  solveStep running

theorem instructionEffect83 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[83]! s = effect 83 s := by
  change step ⟨.mov .q (.reg .rcx) (.imm 0), 7⟩ s = _
  solveStep running

theorem instructionEffect84 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[84]! s = effect 84 s := by
  change step ⟨.mov .q (.reg .r8) (.imm 0), 7⟩ s = _
  solveStep running

theorem instructionEffect85 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[85]! s = effect 85 s := by
  change step ⟨.mov .q (.reg .rdx) (.imm 0), 7⟩ s = _
  solveStep running

theorem instructionEffect86 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[86]! s = effect 86 s := by
  change step ⟨.bin .cmp .q (.reg .r10) (.imm 1), 4⟩ s = _
  solveStep running

theorem instructionEffect87 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[87]! s = effect 87 s := by
  change step ⟨.jcc .ne (25), 2⟩ s = _
  rw [ShellSize.X86_64.conditional_branch _ _ _ _ running]; rfl

theorem instructionEffect88 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[88]! s = effect 88 s := by
  change step ⟨.bin .cmp .q (.reg .r11) (.imm 80), 4⟩ s = _
  solveStep running

theorem instructionEffect89 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[89]! s = effect 89 s := by
  change step ⟨.jcc .ne (3), 2⟩ s = _
  rw [ShellSize.X86_64.conditional_branch _ _ _ _ running]; rfl

theorem instructionEffect90 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[90]! s = effect 90 s := by
  change step ⟨.mov .q (.reg .rax) (.reg .rcx), 3⟩ s = _
  solveStep running

theorem instructionEffect91 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[91]! s = effect 91 s := by
  change step ⟨.mov .q (.reg .r10) (.mem {base := some .rsi, disp := 8}), 4⟩ s = _
  solveStep running

theorem instructionEffect92 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[92]! s = effect 92 s := by
  change step ⟨.mov .q (.reg .r11) (.imm 0), 7⟩ s = _
  solveStep running

private theorem restartOp : instructions[93]! = ⟨.jmp (.rel (-327)), 5⟩ := by decide +kernel

private theorem restartEffect (s : Cpu) : effect 93 s = restart s := by simp [effect]

private theorem longJump (s : Cpu) (running : s.ms = none) :
    X86.step ⟨.jmp (.rel (-327)), 5⟩ s = restart s := by
  exact VarintGet.X86_64.jump_relative s (-327) 5 running

theorem instructionEffect93 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[93]! s = effect 93 s := by
  rw [restartOp,restartEffect]
  exact longJump s running

theorem instructionEffect94 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[94]! s = effect 94 s := by
  change step ⟨.mov .q (.reg .r9) (.mem {base := some .rsi, disp := 16}), 4⟩ s = _
  solveStep running

theorem instructionEffect95 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[95]! s = effect 95 s := by
  change step ⟨.bin .cmp .q (.reg .rax) (.imm 0), 4⟩ s = _
  solveStep running

theorem instructionEffect96 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[96]! s = effect 96 s := by
  change step ⟨.jcc .e (4), 2⟩ s = _
  rw [ShellSize.X86_64.conditional_branch _ _ _ _ running]; rfl

theorem instructionEffect97 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[97]! s = effect 97 s := by
  change step ⟨.bin .or .q (.reg .r9) (.imm 64), 4⟩ s = _
  solveStep running

theorem instructionEffect98 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[98]! s = effect 98 s := by
  change step ⟨.bin .or .q (.reg .r9) (.imm 32), 4⟩ s = _
  solveStep running

theorem instructionEffect99 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[99]! s = effect 99 s := by
  change step ⟨.mov .q (.mem {base := some .rsi, disp := 16}) (.reg .r9), 4⟩ s = _
  solveStep running

theorem instructionEffect100 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[100]! s = effect 100 s := by
  change step ⟨.mov .q (.reg .rax) (.imm 0), 7⟩ s = _
  solveStep running

theorem instructionEffect101 (s : Cpu) (running : s.ms = none) (passed : canonical (s.mem.readSize .q s.regs.rsp) = true) :
    X86.step instructions[101]! s = effect 101 s := by
  have instr : instructions[101]! = ⟨.ret, 1⟩ := rfl
  rw [instr]
  simp [X86.step, Cpu.stopped, running, Op.lockIllegal, Operand.locked, wellFormed2,
    Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.readMem, Ea.addr, Ea.offset,
    Regs.get, effect, load, store,  Cpu.push, Cpu.setRip, Cpu.writeMem,
    Flags.addResult, Flags.subResult, BitVec.zero_sub, Value.trunc, Size.mask,
    BitVec.and_allOnes, Value.signExt, BitVec.signExtend_eq, Scale.toVal, BitVec.mul_comm,
    BitVec.add_assoc, passed]
  all_goals try simp only [show (18446744073709551615#64) = BitVec.allOnes 64 by decide,
    BitVec.and_allOnes, BitVec.xor_self, BitVec.and_self]
  all_goals try simp [Cpu.setReg]

theorem instructionEffect102 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[102]! s = effect 102 s := by
  change step ⟨.mov .q (.reg .rdi) (.reg .rsi), 3⟩ s = _
  solveStep running

theorem instructionEffect103 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[103]! s = effect 103 s := by
  change step ⟨.bin .add .q (.reg .rdi) (.imm 32), 4⟩ s = _
  solveStep running

theorem instructionEffect104 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[104]! s = effect 104 s := by
  change step ⟨.bin .add .q (.reg .rsi) (.imm 24), 4⟩ s = _
  solveStep running

theorem instructionEffect (i : Fin 105) (s : Cpu) (running : s.ms = none)
    (returning : i.val = 101 → canonical (s.mem.readSize .q s.regs.rsp) = true) :
    X86.step instructions[i.val]! s = effect i s := by
  have alternatives : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 ∨ i = 36 ∨ i = 37 ∨ i = 38 ∨ i = 39 ∨ i = 40 ∨ i = 41 ∨ i = 42 ∨ i = 43 ∨ i = 44 ∨ i = 45 ∨ i = 46 ∨ i = 47 ∨ i = 48 ∨ i = 49 ∨ i = 50 ∨ i = 51 ∨ i = 52 ∨ i = 53 ∨ i = 54 ∨ i = 55 ∨ i = 56 ∨ i = 57 ∨ i = 58 ∨ i = 59 ∨ i = 60 ∨ i = 61 ∨ i = 62 ∨ i = 63 ∨ i = 64 ∨ i = 65 ∨ i = 66 ∨ i = 67 ∨ i = 68 ∨ i = 69 ∨ i = 70 ∨ i = 71 ∨ i = 72 ∨ i = 73 ∨ i = 74 ∨ i = 75 ∨ i = 76 ∨ i = 77 ∨ i = 78 ∨ i = 79 ∨ i = 80 ∨ i = 81 ∨ i = 82 ∨ i = 83 ∨ i = 84 ∨ i = 85 ∨ i = 86 ∨ i = 87 ∨ i = 88 ∨ i = 89 ∨ i = 90 ∨ i = 91 ∨ i = 92 ∨ i = 93 ∨ i = 94 ∨ i = 95 ∨ i = 96 ∨ i = 97 ∨ i = 98 ∨ i = 99 ∨ i = 100 ∨ i = 101 ∨ i = 102 ∨ i = 103 ∨ i = 104 := by omega
  rcases alternatives with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact instructionEffect0 s running
  · exact instructionEffect1 s running
  · exact instructionEffect2 s running
  · exact instructionEffect3 s running
  · exact instructionEffect4 s running
  · exact instructionEffect5 s running
  · exact instructionEffect6 s running
  · exact instructionEffect7 s running
  · exact instructionEffect8 s running
  · exact instructionEffect9 s running
  · exact instructionEffect10 s running
  · exact instructionEffect11 s running
  · exact instructionEffect12 s running
  · exact instructionEffect13 s running
  · exact instructionEffect14 s running
  · exact instructionEffect15 s running
  · exact instructionEffect16 s running
  · exact instructionEffect17 s running
  · exact instructionEffect18 s running
  · exact instructionEffect19 s running
  · exact instructionEffect20 s running
  · exact instructionEffect21 s running
  · exact instructionEffect22 s running
  · exact instructionEffect23 s running
  · exact instructionEffect24 s running
  · exact instructionEffect25 s running
  · exact instructionEffect26 s running
  · exact instructionEffect27 s running
  · exact instructionEffect28 s running
  · exact instructionEffect29 s running
  · exact instructionEffect30 s running
  · exact instructionEffect31 s running
  · exact instructionEffect32 s running
  · exact instructionEffect33 s running
  · exact instructionEffect34 s running
  · exact instructionEffect35 s running
  · exact instructionEffect36 s running
  · exact instructionEffect37 s running
  · exact instructionEffect38 s running
  · exact instructionEffect39 s running
  · exact instructionEffect40 s running
  · exact instructionEffect41 s running
  · exact instructionEffect42 s running
  · exact instructionEffect43 s running
  · exact instructionEffect44 s running
  · exact instructionEffect45 s running
  · exact instructionEffect46 s running
  · exact instructionEffect47 s running
  · exact instructionEffect48 s running
  · exact instructionEffect49 s running
  · exact instructionEffect50 s running
  · exact instructionEffect51 s running
  · exact instructionEffect52 s running
  · exact instructionEffect53 s running
  · exact instructionEffect54 s running
  · exact instructionEffect55 s running
  · exact instructionEffect56 s running
  · exact instructionEffect57 s running
  · exact instructionEffect58 s running
  · exact instructionEffect59 s running
  · exact instructionEffect60 s running
  · exact instructionEffect61 s running
  · exact instructionEffect62 s running
  · exact instructionEffect63 s running
  · exact instructionEffect64 s running
  · exact instructionEffect65 s running
  · exact instructionEffect66 s running
  · exact instructionEffect67 s running
  · exact instructionEffect68 s running
  · exact instructionEffect69 s running
  · exact instructionEffect70 s running
  · exact instructionEffect71 s running
  · exact instructionEffect72 s running
  · exact instructionEffect73 s running
  · exact instructionEffect74 s running
  · exact instructionEffect75 s running
  · exact instructionEffect76 s running
  · exact instructionEffect77 s running
  · exact instructionEffect78 s running
  · exact instructionEffect79 s running
  · exact instructionEffect80 s running
  · exact instructionEffect81 s running
  · exact instructionEffect82 s running
  · exact instructionEffect83 s running
  · exact instructionEffect84 s running
  · exact instructionEffect85 s running
  · exact instructionEffect86 s running
  · exact instructionEffect87 s running
  · exact instructionEffect88 s running
  · exact instructionEffect89 s running
  · exact instructionEffect90 s running
  · exact instructionEffect91 s running
  · exact instructionEffect92 s running
  · exact instructionEffect93 s running
  · exact instructionEffect94 s running
  · exact instructionEffect95 s running
  · exact instructionEffect96 s running
  · exact instructionEffect97 s running
  · exact instructionEffect98 s running
  · exact instructionEffect99 s running
  · exact instructionEffect100 s running
  · exact instructionEffect101 s running (returning rfl)
  · exact instructionEffect102 s running
  · exact instructionEffect103 s running
  · exact instructionEffect104 s running

end Libp2p.CtlExtensions.X86_64
