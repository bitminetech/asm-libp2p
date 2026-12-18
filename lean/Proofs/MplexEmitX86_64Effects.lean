import Proofs.ShellClockX86_64LinuxEffect
import Proofs.HandleX86_64Steps
import Proofs.OnStreamCloseX86_64Steps
import Proofs.VarintPutX86_64
import Models.MplexEmitX86_64
import Proofs.ShellSizeX86_64Steps
import Proofs.ShellAddressX86_64Steps

namespace Libp2p.MplexEmit.X86_64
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

set_option maxRecDepth 10000
set_option maxRecDepth 10000
@[simp] theorem fin0 : (0 : Fin 166).val = 0 := rfl
@[simp] theorem fin1 : (1 : Fin 166).val = 1 := rfl
@[simp] theorem fin2 : (2 : Fin 166).val = 2 := rfl
@[simp] theorem fin3 : (3 : Fin 166).val = 3 := rfl
@[simp] theorem fin4 : (4 : Fin 166).val = 4 := rfl
@[simp] theorem fin5 : (5 : Fin 166).val = 5 := rfl
@[simp] theorem fin6 : (6 : Fin 166).val = 6 := rfl
@[simp] theorem fin7 : (7 : Fin 166).val = 7 := rfl
@[simp] theorem fin8 : (8 : Fin 166).val = 8 := rfl
@[simp] theorem fin9 : (9 : Fin 166).val = 9 := rfl
@[simp] theorem fin10 : (10 : Fin 166).val = 10 := rfl
@[simp] theorem fin11 : (11 : Fin 166).val = 11 := rfl
@[simp] theorem fin12 : (12 : Fin 166).val = 12 := rfl
@[simp] theorem fin13 : (13 : Fin 166).val = 13 := rfl
@[simp] theorem fin14 : (14 : Fin 166).val = 14 := rfl
@[simp] theorem fin15 : (15 : Fin 166).val = 15 := rfl
@[simp] theorem fin16 : (16 : Fin 166).val = 16 := rfl
@[simp] theorem fin17 : (17 : Fin 166).val = 17 := rfl
@[simp] theorem fin18 : (18 : Fin 166).val = 18 := rfl
@[simp] theorem fin19 : (19 : Fin 166).val = 19 := rfl
@[simp] theorem fin20 : (20 : Fin 166).val = 20 := rfl
@[simp] theorem fin21 : (21 : Fin 166).val = 21 := rfl
@[simp] theorem fin22 : (22 : Fin 166).val = 22 := rfl
@[simp] theorem fin23 : (23 : Fin 166).val = 23 := rfl
@[simp] theorem fin24 : (24 : Fin 166).val = 24 := rfl
@[simp] theorem fin25 : (25 : Fin 166).val = 25 := rfl
@[simp] theorem fin26 : (26 : Fin 166).val = 26 := rfl
@[simp] theorem fin27 : (27 : Fin 166).val = 27 := rfl
@[simp] theorem fin28 : (28 : Fin 166).val = 28 := rfl
@[simp] theorem fin29 : (29 : Fin 166).val = 29 := rfl
@[simp] theorem fin30 : (30 : Fin 166).val = 30 := rfl
@[simp] theorem fin31 : (31 : Fin 166).val = 31 := rfl
@[simp] theorem fin32 : (32 : Fin 166).val = 32 := rfl
@[simp] theorem fin33 : (33 : Fin 166).val = 33 := rfl
@[simp] theorem fin34 : (34 : Fin 166).val = 34 := rfl
@[simp] theorem fin35 : (35 : Fin 166).val = 35 := rfl
@[simp] theorem fin36 : (36 : Fin 166).val = 36 := rfl
@[simp] theorem fin37 : (37 : Fin 166).val = 37 := rfl
@[simp] theorem fin38 : (38 : Fin 166).val = 38 := rfl
@[simp] theorem fin39 : (39 : Fin 166).val = 39 := rfl
@[simp] theorem fin40 : (40 : Fin 166).val = 40 := rfl
@[simp] theorem fin41 : (41 : Fin 166).val = 41 := rfl
@[simp] theorem fin42 : (42 : Fin 166).val = 42 := rfl
@[simp] theorem fin43 : (43 : Fin 166).val = 43 := rfl
@[simp] theorem fin44 : (44 : Fin 166).val = 44 := rfl
@[simp] theorem fin45 : (45 : Fin 166).val = 45 := rfl
@[simp] theorem fin46 : (46 : Fin 166).val = 46 := rfl
@[simp] theorem fin47 : (47 : Fin 166).val = 47 := rfl
@[simp] theorem fin48 : (48 : Fin 166).val = 48 := rfl
@[simp] theorem fin49 : (49 : Fin 166).val = 49 := rfl
@[simp] theorem fin50 : (50 : Fin 166).val = 50 := rfl
@[simp] theorem fin51 : (51 : Fin 166).val = 51 := rfl
@[simp] theorem fin52 : (52 : Fin 166).val = 52 := rfl
@[simp] theorem fin53 : (53 : Fin 166).val = 53 := rfl
@[simp] theorem fin54 : (54 : Fin 166).val = 54 := rfl
@[simp] theorem fin55 : (55 : Fin 166).val = 55 := rfl
@[simp] theorem fin56 : (56 : Fin 166).val = 56 := rfl
@[simp] theorem fin57 : (57 : Fin 166).val = 57 := rfl
@[simp] theorem fin58 : (58 : Fin 166).val = 58 := rfl
@[simp] theorem fin59 : (59 : Fin 166).val = 59 := rfl
@[simp] theorem fin60 : (60 : Fin 166).val = 60 := rfl
@[simp] theorem fin61 : (61 : Fin 166).val = 61 := rfl
@[simp] theorem fin62 : (62 : Fin 166).val = 62 := rfl
@[simp] theorem fin63 : (63 : Fin 166).val = 63 := rfl
@[simp] theorem fin64 : (64 : Fin 166).val = 64 := rfl
@[simp] theorem fin65 : (65 : Fin 166).val = 65 := rfl
@[simp] theorem fin66 : (66 : Fin 166).val = 66 := rfl
@[simp] theorem fin67 : (67 : Fin 166).val = 67 := rfl
@[simp] theorem fin68 : (68 : Fin 166).val = 68 := rfl
@[simp] theorem fin69 : (69 : Fin 166).val = 69 := rfl
@[simp] theorem fin70 : (70 : Fin 166).val = 70 := rfl
@[simp] theorem fin71 : (71 : Fin 166).val = 71 := rfl
@[simp] theorem fin72 : (72 : Fin 166).val = 72 := rfl
@[simp] theorem fin73 : (73 : Fin 166).val = 73 := rfl
@[simp] theorem fin74 : (74 : Fin 166).val = 74 := rfl
@[simp] theorem fin75 : (75 : Fin 166).val = 75 := rfl
@[simp] theorem fin76 : (76 : Fin 166).val = 76 := rfl
@[simp] theorem fin77 : (77 : Fin 166).val = 77 := rfl
@[simp] theorem fin78 : (78 : Fin 166).val = 78 := rfl
@[simp] theorem fin79 : (79 : Fin 166).val = 79 := rfl
@[simp] theorem fin80 : (80 : Fin 166).val = 80 := rfl
@[simp] theorem fin81 : (81 : Fin 166).val = 81 := rfl
@[simp] theorem fin82 : (82 : Fin 166).val = 82 := rfl
@[simp] theorem fin83 : (83 : Fin 166).val = 83 := rfl
@[simp] theorem fin84 : (84 : Fin 166).val = 84 := rfl
@[simp] theorem fin85 : (85 : Fin 166).val = 85 := rfl
@[simp] theorem fin86 : (86 : Fin 166).val = 86 := rfl
@[simp] theorem fin87 : (87 : Fin 166).val = 87 := rfl
@[simp] theorem fin88 : (88 : Fin 166).val = 88 := rfl
@[simp] theorem fin89 : (89 : Fin 166).val = 89 := rfl
@[simp] theorem fin90 : (90 : Fin 166).val = 90 := rfl
@[simp] theorem fin91 : (91 : Fin 166).val = 91 := rfl
@[simp] theorem fin92 : (92 : Fin 166).val = 92 := rfl
@[simp] theorem fin93 : (93 : Fin 166).val = 93 := rfl
@[simp] theorem fin94 : (94 : Fin 166).val = 94 := rfl
@[simp] theorem fin95 : (95 : Fin 166).val = 95 := rfl
@[simp] theorem fin96 : (96 : Fin 166).val = 96 := rfl
@[simp] theorem fin97 : (97 : Fin 166).val = 97 := rfl
@[simp] theorem fin98 : (98 : Fin 166).val = 98 := rfl
@[simp] theorem fin99 : (99 : Fin 166).val = 99 := rfl
@[simp] theorem fin100 : (100 : Fin 166).val = 100 := rfl
@[simp] theorem fin101 : (101 : Fin 166).val = 101 := rfl
@[simp] theorem fin102 : (102 : Fin 166).val = 102 := rfl
@[simp] theorem fin103 : (103 : Fin 166).val = 103 := rfl
@[simp] theorem fin104 : (104 : Fin 166).val = 104 := rfl
@[simp] theorem fin105 : (105 : Fin 166).val = 105 := rfl
@[simp] theorem fin106 : (106 : Fin 166).val = 106 := rfl
@[simp] theorem fin107 : (107 : Fin 166).val = 107 := rfl
@[simp] theorem fin108 : (108 : Fin 166).val = 108 := rfl
@[simp] theorem fin109 : (109 : Fin 166).val = 109 := rfl
@[simp] theorem fin110 : (110 : Fin 166).val = 110 := rfl
@[simp] theorem fin111 : (111 : Fin 166).val = 111 := rfl
@[simp] theorem fin112 : (112 : Fin 166).val = 112 := rfl
@[simp] theorem fin113 : (113 : Fin 166).val = 113 := rfl
@[simp] theorem fin114 : (114 : Fin 166).val = 114 := rfl
@[simp] theorem fin115 : (115 : Fin 166).val = 115 := rfl
@[simp] theorem fin116 : (116 : Fin 166).val = 116 := rfl
@[simp] theorem fin117 : (117 : Fin 166).val = 117 := rfl
@[simp] theorem fin118 : (118 : Fin 166).val = 118 := rfl
@[simp] theorem fin119 : (119 : Fin 166).val = 119 := rfl
@[simp] theorem fin120 : (120 : Fin 166).val = 120 := rfl
@[simp] theorem fin121 : (121 : Fin 166).val = 121 := rfl
@[simp] theorem fin122 : (122 : Fin 166).val = 122 := rfl
@[simp] theorem fin123 : (123 : Fin 166).val = 123 := rfl
@[simp] theorem fin124 : (124 : Fin 166).val = 124 := rfl
@[simp] theorem fin125 : (125 : Fin 166).val = 125 := rfl
@[simp] theorem fin126 : (126 : Fin 166).val = 126 := rfl
@[simp] theorem fin127 : (127 : Fin 166).val = 127 := rfl
@[simp] theorem fin128 : (128 : Fin 166).val = 128 := rfl
@[simp] theorem fin129 : (129 : Fin 166).val = 129 := rfl
@[simp] theorem fin130 : (130 : Fin 166).val = 130 := rfl
@[simp] theorem fin131 : (131 : Fin 166).val = 131 := rfl
@[simp] theorem fin132 : (132 : Fin 166).val = 132 := rfl
@[simp] theorem fin133 : (133 : Fin 166).val = 133 := rfl
@[simp] theorem fin134 : (134 : Fin 166).val = 134 := rfl
@[simp] theorem fin135 : (135 : Fin 166).val = 135 := rfl
@[simp] theorem fin136 : (136 : Fin 166).val = 136 := rfl
@[simp] theorem fin137 : (137 : Fin 166).val = 137 := rfl
@[simp] theorem fin138 : (138 : Fin 166).val = 138 := rfl
@[simp] theorem fin139 : (139 : Fin 166).val = 139 := rfl
@[simp] theorem fin140 : (140 : Fin 166).val = 140 := rfl
@[simp] theorem fin141 : (141 : Fin 166).val = 141 := rfl
@[simp] theorem fin142 : (142 : Fin 166).val = 142 := rfl
@[simp] theorem fin143 : (143 : Fin 166).val = 143 := rfl
@[simp] theorem fin144 : (144 : Fin 166).val = 144 := rfl
@[simp] theorem fin145 : (145 : Fin 166).val = 145 := rfl
@[simp] theorem fin146 : (146 : Fin 166).val = 146 := rfl
@[simp] theorem fin147 : (147 : Fin 166).val = 147 := rfl
@[simp] theorem fin148 : (148 : Fin 166).val = 148 := rfl
@[simp] theorem fin149 : (149 : Fin 166).val = 149 := rfl
@[simp] theorem fin150 : (150 : Fin 166).val = 150 := rfl
@[simp] theorem fin151 : (151 : Fin 166).val = 151 := rfl
@[simp] theorem fin152 : (152 : Fin 166).val = 152 := rfl
@[simp] theorem fin153 : (153 : Fin 166).val = 153 := rfl
@[simp] theorem fin154 : (154 : Fin 166).val = 154 := rfl
@[simp] theorem fin155 : (155 : Fin 166).val = 155 := rfl
@[simp] theorem fin156 : (156 : Fin 166).val = 156 := rfl
@[simp] theorem fin157 : (157 : Fin 166).val = 157 := rfl
@[simp] theorem fin158 : (158 : Fin 166).val = 158 := rfl
@[simp] theorem fin159 : (159 : Fin 166).val = 159 := rfl
@[simp] theorem fin160 : (160 : Fin 166).val = 160 := rfl
@[simp] theorem fin161 : (161 : Fin 166).val = 161 := rfl
@[simp] theorem fin162 : (162 : Fin 166).val = 162 := rfl
@[simp] theorem fin163 : (163 : Fin 166).val = 163 := rfl
@[simp] theorem fin164 : (164 : Fin 166).val = 164 := rfl
@[simp] theorem fin165 : (165 : Fin 166).val = 165 := rfl

def again (k : Val) (s : Cpu) := s.setRipChecked (s.rip + BitVec.ofNat 64 5 + k)

def effectWith (back : Val → Cpu → Cpu) (i : Fin 166) (s : Cpu) : Cpu :=
  match i.val with
  | 0 => (s.push .q s.regs.rbx).setRip (s.rip+1)
  | 1 => (s.push .q s.regs.rbp).setRip (s.rip+1)
  | 2 => (s.push .q s.regs.r12).setRip (s.rip+2)
  | 3 => (s.push .q s.regs.r13).setRip (s.rip+2)
  | 4 => (s.push .q s.regs.r14).setRip (s.rip+2)
  | 5 => (s.push .q s.regs.r15).setRip (s.rip+2)
  | 6 => ((s.setFlags (Flags.sub .q s.regs.rsp 152 s.flags)).setReg .q .rsp (s.regs.rsp-152)).setRip (s.rip+7)
  | 7 => (s.setReg .q .r15 s.regs.rdi).setRip (s.rip+3)
  | 8 => (s.setReg .q .r14 s.regs.rcx).setRip (s.rip+3)
  | 9 => load s .rbp (s.regs.rsi+8) 4
  | 10 => ((s.setFlags (Flags.add .q s.regs.rbp s.regs.r15 s.flags)).setReg .q .rbp (s.regs.rbp+s.regs.r15)).setRip (s.rip+3)
  | 11 => load s .rbx (s.regs.rsi+16) 4
  | 12 => ((s.setFlags (Flags.add .q s.regs.rbx s.regs.rdx s.flags)).setReg .q .rbx (s.regs.rbx+s.regs.rdx)).setRip (s.rip+3)
  | 13 => (s.setReg .q .r12 s.regs.rbx).setRip (s.rip+3)
  | 14 => load s .r13 (s.regs.rsi+24) 4
  | 15 => ((s.setFlags (Flags.add .q s.regs.r13 s.regs.rbx s.flags)).setReg .q .r13 (s.regs.r13+s.regs.rbx)).setRip (s.rip+3)
  | 16 => load s .rax (s.regs.rbp+24) 4
  | 17 => store s (s.regs.rsp) s.regs.rax 4
  | 18 => load s .rcx (s.regs.rbp+16) 4
  | 19 => store s (s.regs.rsp+8) s.regs.rcx 5
  | 20 => (s.undefBit.2.setFlags (Flags.logic .q (s.regs.rax &&& 32) s.undefBit.1 s.flags)).setRip (s.rip+6)
  | 21 => if Cc.eval .e s.flags then s.setRipChecked (s.rip+2+(43)) else s.setRip (s.rip+2)
  | 22 => (s.setReg .q .rcx s.regs.r13).setRip (s.rip+3)
  | 23 => ((s.setFlags (Flags.sub .q s.regs.rcx s.regs.r12 s.flags)).setReg .q .rcx (s.regs.rcx-s.regs.r12)).setRip (s.rip+3)
  | 24 => (s.setFlags (Flags.sub .q s.regs.rcx 16 s.flags)).setRip (s.rip+4)
  | 25 => if Cc.eval .b s.flags then s.setRipChecked (s.rip+6+(529)) else s.setRip (s.rip+6)
  | 26 => ((s.undefBit.2.setFlags (Flags.logic .q (s.regs.rax &&& 1) s.undefBit.1 s.flags)).setReg .q .rax (s.regs.rax &&& 1)).setRip (s.rip+4)
  | 27 => ((s.setFlags (Flags.add .q s.regs.rax 5 s.flags)).setReg .q .rax (s.regs.rax+5)).setRip (s.rip+4)
  | 28 => store s (s.regs.rsp+16) s.regs.rax 5
  | 29 => store s (s.regs.rsp+24) 0 9
  | 30 => s.setRipChecked (s.rip+5+(250))
  | 31 => (s.undefBit.2.setFlags (Flags.logic .q (s.regs.rax &&& 2) s.undefBit.1 s.flags)).setRip (s.rip+6)
  | 32 => if Cc.eval .e s.flags then s.setRipChecked (s.rip+2+(69)) else s.setRip (s.rip+2)
  | 33 => (s.setReg .q .rcx s.regs.r13).setRip (s.rip+3)
  | 34 => ((s.setFlags (Flags.sub .q s.regs.rcx s.regs.r12 s.flags)).setReg .q .rcx (s.regs.rcx-s.regs.r12)).setRip (s.rip+3)
  | 35 => (s.setFlags (Flags.sub .q s.regs.rcx 48 s.flags)).setRip (s.rip+4)
  | 36 => if Cc.eval .b s.flags then s.setRipChecked (s.rip+6+(478)) else s.setRip (s.rip+6)
  | 37 => store s (s.regs.rsp+16) 0 9
  | 38 => load s .rax (s.regs.rsp+8) 5
  | 39 => zero s .r8 3
  | 40 => (s.setReg .d .rcx 10).setRip (s.rip+5)
  | 41 => zero s .rdx 2
  | 42 => ShellClock.X86_64.Linux.divStep s s.regs.rcx (s.rip+3)
  | 43 => ((s.setFlags (Flags.add .d (Value.trunc .d s.regs.rdx) 48 s.flags)).setReg .d .rdx (Value.trunc .d (Value.trunc .d s.regs.rdx + 48))).setRip (s.rip+3)
  | 44 => ({s with mem := s.mem.writeSize .b (s.regs.rsp+s.regs.r8+32) (Value.trunc .b s.regs.rdx)} : Cpu).setRip (s.rip+5)
  | 45 => ((s.setFlags (Flags.inc .q s.regs.r8 s.flags)).setReg .q .r8 (s.regs.r8+1)).setRip (s.rip+3)
  | 46 => (s.undefBit.2.setFlags (Flags.logic .q s.regs.rax s.undefBit.1 s.flags)).setRip (s.rip+3)
  | 47 => if Cc.eval .ne s.flags then s.setRipChecked (s.rip+2+(-21)) else s.setRip (s.rip+2)
  | 48 => store s (s.regs.rsp+24) s.regs.r8 5
  | 49 => s.setRipChecked (s.rip+5+(173))
  | 50 => load s .rax (s.regs.rbp+88) 4
  | 51 => (s.setFlags (Flags.sub .q s.regs.rax (-1) s.flags)).setRip (s.rip+4)
  | 52 => if Cc.eval .e s.flags then s.setRipChecked (s.rip+2+(62)) else s.setRip (s.rip+2)
  | 53 => (s.setReg .q .rcx s.regs.r13).setRip (s.rip+3)
  | 54 => ((s.setFlags (Flags.sub .q s.regs.rcx s.regs.r12 s.flags)).setReg .q .rcx (s.regs.rcx-s.regs.r12)).setRip (s.rip+3)
  | 55 => (s.setFlags (Flags.sub .q s.regs.rcx 17 s.flags)).setRip (s.rip+4)
  | 56 => if Cc.eval .b s.flags then s.setRipChecked (s.rip+6+(399)) else s.setRip (s.rip+6)
  | 57 => ((s.setFlags (Flags.sub .q s.regs.rcx 16 s.flags)).setReg .q .rcx (s.regs.rcx-16)).setRip (s.rip+4)
  | 58 => ((s.setFlags (Flags.add .q s.regs.rax s.regs.r15 s.flags)).setReg .q .rax (s.regs.rax+s.regs.r15)).setRip (s.rip+3)
  | 59 => load s .rdx (s.regs.rax+8) 4
  | 60 => ((s.setFlags (Flags.sub .q s.regs.rdx (s.mem.readSize .q (s.regs.rax+16)) s.flags)).setReg .q .rdx (s.regs.rdx-(s.mem.readSize .q (s.regs.rax+16)))).setRip (s.rip+4)
  | 61 => (s.setFlags (Flags.sub .q s.regs.rdx s.regs.rcx s.flags)).setRip (s.rip+3)
  | 62 => if Cc.eval .ae s.flags then (s.setReg .q .rdx s.regs.rcx).setRip (s.rip+4) else s.setRip (s.rip+4)
  | 63 => store s (s.regs.rsp+24) s.regs.rdx 5
  | 64 => load s .rax (s.regs.rsp) 4
  | 65 => ((s.undefBit.2.setFlags (Flags.logic .q (s.regs.rax &&& 1) s.undefBit.1 s.flags)).setReg .q .rax (s.regs.rax &&& 1)).setRip (s.rip+4)
  | 66 => ((s.setFlags (Flags.add .q s.regs.rax 1 s.flags)).setReg .q .rax (s.regs.rax+1)).setRip (s.rip+4)
  | 67 => store s (s.regs.rsp+16) s.regs.rax 5
  | 68 => s.setRipChecked (s.rip+2+(101))
  | 69 => load s .rax (s.regs.rsp) 4
  | 70 => (s.undefBit.2.setFlags (Flags.logic .q (s.regs.rax &&& 8) s.undefBit.1 s.flags)).setRip (s.rip+6)
  | 71 => if Cc.eval .e s.flags then s.setRipChecked (s.rip+2+(48)) else s.setRip (s.rip+2)
  | 72 => (s.undefBit.2.setFlags (Flags.logic .q (s.regs.rax &&& 16) s.undefBit.1 s.flags)).setRip (s.rip+6)
  | 73 => if Cc.eval .ne s.flags then s.setRipChecked (s.rip+2+(40)) else s.setRip (s.rip+2)
  | 74 => (s.setReg .q .rcx s.regs.r13).setRip (s.rip+3)
  | 75 => ((s.setFlags (Flags.sub .q s.regs.rcx s.regs.r12 s.flags)).setReg .q .rcx (s.regs.rcx-s.regs.r12)).setRip (s.rip+3)
  | 76 => (s.setFlags (Flags.sub .q s.regs.rcx 16 s.flags)).setRip (s.rip+4)
  | 77 => if Cc.eval .b s.flags then s.setRipChecked (s.rip+6+(317)) else s.setRip (s.rip+6)
  | 78 => ((s.undefBit.2.setFlags (Flags.logic .q (s.regs.rax &&& 1) s.undefBit.1 s.flags)).setReg .q .rax (s.regs.rax &&& 1)).setRip (s.rip+4)
  | 79 => ((s.setFlags (Flags.add .q s.regs.rax 3 s.flags)).setReg .q .rax (s.regs.rax+3)).setRip (s.rip+4)
  | 80 => store s (s.regs.rsp+16) s.regs.rax 5
  | 81 => store s (s.regs.rsp+24) 0 9
  | 82 => s.setRipChecked (s.rip+2+(41))
  | 83 => load s .rax (s.regs.rsp) 4
  | 84 => (s.undefBit.2.setFlags (Flags.logic .q (s.regs.rax &&& 64) s.undefBit.1 s.flags)).setRip (s.rip+6)
  | 85 => if Cc.eval .e s.flags then s.setRipChecked (s.rip+6+(277)) else s.setRip (s.rip+6)
  | 86 => (s.undefBit.2.setFlags (Flags.logic .q (s.regs.rax &&& 16) s.undefBit.1 s.flags)).setRip (s.rip+6)
  | 87 => if Cc.eval .e s.flags then s.setRipChecked (s.rip+6+(265)) else s.setRip (s.rip+6)
  | 88 => store (s.undefBit.2.setFlags (Flags.logic .q ((s.mem.readSize .q (s.regs.rsp)) ||| 256) s.undefBit.1 s.flags)) (s.regs.rsp) ((s.mem.readSize .q (s.regs.rsp)) ||| 256) 8
  | 89 => s.setRipChecked (s.rip+5+(252))
  | 90 => load s .rsi (s.regs.rsp+8) 5
  | 91 => shift s .shl .rsi 3 (s.regs.rsi <<< (3 : Nat))
  | 92 => ((s.undefBit.2.setFlags (Flags.logic .q (s.regs.rsi ||| s.mem.readSize .q (s.regs.rsp+16)) s.undefBit.1 s.flags)).setReg .q .rsi (s.regs.rsi ||| s.mem.readSize .q (s.regs.rsp+16))).setRip (s.rip+5)
  | 93 => load s .rdx (s.regs.rsp+24) 5
  | 94 => store s (s.regs.rsp+64) s.regs.rsi 5
  | 95 => store s (s.regs.rsp+72) s.regs.rdx 5
  | 96 => (s.setReg .q .rdi (s.regs.rsp+64)).setRip (s.rip+5)
  | 97 => (s.setReg .q .rsi (s.regs.rsp+80)).setRip (s.rip+5)
  | 98 => callEffect (-1609) s
  | 99 => load s .rcx (s.regs.rsp+80) 5
  | 100 => (s.setReg .q .rsi (s.regs.rsp+88)).setRip (s.rip+5)
  | 101 => (s.setReg .d .rdx (Value.zext .b (s.mem.readSize .b s.regs.rsi))).setRip (s.rip+3)
  | 102 => ({s with mem := s.mem.writeSize .b s.regs.r12 (Value.trunc .b s.regs.rdx)} : Cpu).setRip (s.rip+4)
  | 103 => ((s.setFlags (Flags.inc .q s.regs.rsi s.flags)).setReg .q .rsi (s.regs.rsi+1)).setRip (s.rip+3)
  | 104 => ((s.setFlags (Flags.inc .q s.regs.r12 s.flags)).setReg .q .r12 (s.regs.r12+1)).setRip (s.rip+3)
  | 105 => ((s.setFlags (Flags.dec .q s.regs.rcx s.flags)).setReg .q .rcx (s.regs.rcx-1)).setRip (s.rip+3)
  | 106 => if Cc.eval .ne s.flags then s.setRipChecked (s.rip+2+(-18)) else s.setRip (s.rip+2)
  | 107 => load s .rcx (s.regs.rsp+104) 5
  | 108 => (s.setReg .q .rsi (s.regs.rsp+112)).setRip (s.rip+5)
  | 109 => (s.setReg .d .rdx (Value.zext .b (s.mem.readSize .b s.regs.rsi))).setRip (s.rip+3)
  | 110 => ({s with mem := s.mem.writeSize .b s.regs.r12 (Value.trunc .b s.regs.rdx)} : Cpu).setRip (s.rip+4)
  | 111 => ((s.setFlags (Flags.inc .q s.regs.rsi s.flags)).setReg .q .rsi (s.regs.rsi+1)).setRip (s.rip+3)
  | 112 => ((s.setFlags (Flags.inc .q s.regs.r12 s.flags)).setReg .q .r12 (s.regs.r12+1)).setRip (s.rip+3)
  | 113 => ((s.setFlags (Flags.dec .q s.regs.rcx s.flags)).setReg .q .rcx (s.regs.rcx-1)).setRip (s.rip+3)
  | 114 => if Cc.eval .ne s.flags then s.setRipChecked (s.rip+2+(-18)) else s.setRip (s.rip+2)
  | 115 => load s .rax (s.regs.rsp+16) 5
  | 116 => (s.undefBit.2.setFlags (Flags.logic .q s.regs.rax s.undefBit.1 s.flags)).setRip (s.rip+3)
  | 117 => if Cc.eval .e s.flags then s.setRipChecked (s.rip+2+(22)) else s.setRip (s.rip+2)
  | 118 => (s.setFlags (Flags.sub .q s.regs.rax 3 s.flags)).setRip (s.rip+4)
  | 119 => if Cc.eval .b s.flags then s.setRipChecked (s.rip+2+(51)) else s.setRip (s.rip+2)
  | 120 => (s.setFlags (Flags.sub .q s.regs.rax 5 s.flags)).setRip (s.rip+4)
  | 121 => if Cc.eval .b s.flags then s.setRipChecked (s.rip+2+(120)) else s.setRip (s.rip+2)
  | 122 => store (s.undefBit.2.setFlags (Flags.logic .q ((s.mem.readSize .q (s.regs.rsp)) ||| 256) s.undefBit.1 s.flags)) (s.regs.rsp) ((s.mem.readSize .q (s.regs.rsp)) ||| 256) 8
  | 123 => s.setRipChecked (s.rip+2+(120))
  | 124 => load s .rcx (s.regs.rsp+24) 5
  | 125 => ((s.setFlags (Flags.dec .q s.regs.rcx s.flags)).setReg .q .rcx (s.regs.rcx-1)).setRip (s.rip+3)
  | 126 => (s.setReg .d .rdx (Value.zext .b (s.mem.readSize .b (s.regs.rsp+s.regs.rcx+32)))).setRip (s.rip+5)
  | 127 => ({s with mem := s.mem.writeSize .b s.regs.r12 (Value.trunc .b s.regs.rdx)} : Cpu).setRip (s.rip+4)
  | 128 => ((s.setFlags (Flags.inc .q s.regs.r12 s.flags)).setReg .q .r12 (s.regs.r12+1)).setRip (s.rip+3)
  | 129 => (s.undefBit.2.setFlags (Flags.logic .q s.regs.rcx s.undefBit.1 s.flags)).setRip (s.rip+3)
  | 130 => if Cc.eval .ne s.flags then s.setRipChecked (s.rip+2+(-20)) else s.setRip (s.rip+2)
  | 131 => store (s.undefBit.2.setFlags (Flags.logic .q ((s.mem.readSize .q (s.regs.rsp)) &&& (-3)) s.undefBit.1 s.flags)) (s.regs.rsp) ((s.mem.readSize .q (s.regs.rsp)) &&& (-3)) 5
  | 132 => back (-340) s
  | 133 => (s.setReg .q .rdi s.regs.rbp).setRip (s.rip+3)
  | 134 => (s.setReg .q .rsi s.regs.r12).setRip (s.rip+3)
  | 135 => load s .rdx (s.regs.rsp+24) 5
  | 136 => load s .rax (s.regs.rdi+88) 4
  | 137 => ((s.setFlags (Flags.sub .q s.regs.rdi s.regs.r15 s.flags)).setReg .q .rdi (s.regs.rdi-s.regs.r15)).setRip (s.rip+3)
  | 138 => store s (s.regs.rsp+64) s.regs.rax 5
  | 139 => store s (s.regs.rsp+72) s.regs.rdx 5
  | 140 => store s (s.regs.rsp+80) s.regs.rdi 5
  | 141 => (s.setReg .q .rdx s.regs.rsi).setRip (s.rip+3)
  | 142 => ((s.undefBit.2.setFlags (Flags.logic .q (s.regs.rsi &&& 7) s.undefBit.1 s.flags)).setReg .q .rsi (s.regs.rsi &&& 7)).setRip (s.rip+4)
  | 143 => store s (s.regs.rsp+88) s.regs.rsi 5
  | 144 => ((s.undefBit.2.setFlags (Flags.logic .q (s.regs.rdx &&& (-8)) s.undefBit.1 s.flags)).setReg .q .rdx (s.regs.rdx &&& (-8))).setRip (s.rip+4)
  | 145 => (s.setReg .q .rdi s.regs.r15).setRip (s.rip+3)
  | 146 => (s.setReg .q .rsi (s.regs.rsp+64)).setRip (s.rip+5)
  | 147 => callEffect (-1746) s
  | 148 => load s .rax (s.regs.rsp+72) 5
  | 149 => ((s.setFlags (Flags.add .q s.regs.r12 s.regs.rax s.flags)).setReg .q .r12 (s.regs.r12+s.regs.rax)).setRip (s.rip+3)
  | 150 => back (-415) s
  | 151 => store (s.undefBit.2.setFlags (Flags.logic .q ((s.mem.readSize .q (s.regs.rsp)) ||| 16) s.undefBit.1 s.flags)) (s.regs.rsp) ((s.mem.readSize .q (s.regs.rsp)) ||| 16) 5
  | 152 => back (-293) s
  | 153 => load s .rax (s.regs.rsp) 4
  | 154 => store s (s.regs.rbp+24) s.regs.rax 4
  | 155 => ((s.setFlags (Flags.sub .q s.regs.r12 s.regs.rbx s.flags)).setReg .q .r12 (s.regs.r12-s.regs.rbx)).setRip (s.rip+3)
  | 156 => store s (s.regs.r14) s.regs.r12 3
  | 157 => zero s .rax 2
  | 158 => ((s.setFlags (Flags.add .q s.regs.rsp 152 s.flags)).setReg .q .rsp (s.regs.rsp+152)).setRip (s.rip+7)
  | 159 => ((s.setReg .q .rsp (s.regs.rsp+8)).setReg .q .r15 (s.mem.readSize .q s.regs.rsp)).setRip (s.rip+2)
  | 160 => ((s.setReg .q .rsp (s.regs.rsp+8)).setReg .q .r14 (s.mem.readSize .q s.regs.rsp)).setRip (s.rip+2)
  | 161 => ((s.setReg .q .rsp (s.regs.rsp+8)).setReg .q .r13 (s.mem.readSize .q s.regs.rsp)).setRip (s.rip+2)
  | 162 => ((s.setReg .q .rsp (s.regs.rsp+8)).setReg .q .r12 (s.mem.readSize .q s.regs.rsp)).setRip (s.rip+2)
  | 163 => ((s.setReg .q .rsp (s.regs.rsp+8)).setReg .q .rbp (s.mem.readSize .q s.regs.rsp)).setRip (s.rip+1)
  | 164 => ((s.setReg .q .rsp (s.regs.rsp+8)).setReg .q .rbx (s.mem.readSize .q s.regs.rsp)).setRip (s.rip+1)
  | _ => (s.setReg .q .rsp (s.regs.rsp+8)).setRip (s.mem.readSize .q s.regs.rsp)
abbrev effect := effectWith again

end Libp2p.MplexEmit.X86_64
