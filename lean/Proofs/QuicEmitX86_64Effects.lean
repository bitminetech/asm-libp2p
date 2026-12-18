import Proofs.HandleX86_64Steps
import Proofs.OnStreamCloseX86_64Steps
import Proofs.VarintPutX86_64
import Models.QuicEmitX86_64
import Proofs.ShellSizeX86_64Steps
import Proofs.ShellAddressX86_64Steps

namespace Libp2p.QuicEmit.X86_64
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
@[simp] theorem fin0 : (0 : Fin 176).val = 0 := rfl
@[simp] theorem fin1 : (1 : Fin 176).val = 1 := rfl
@[simp] theorem fin2 : (2 : Fin 176).val = 2 := rfl
@[simp] theorem fin3 : (3 : Fin 176).val = 3 := rfl
@[simp] theorem fin4 : (4 : Fin 176).val = 4 := rfl
@[simp] theorem fin5 : (5 : Fin 176).val = 5 := rfl
@[simp] theorem fin6 : (6 : Fin 176).val = 6 := rfl
@[simp] theorem fin7 : (7 : Fin 176).val = 7 := rfl
@[simp] theorem fin8 : (8 : Fin 176).val = 8 := rfl
@[simp] theorem fin9 : (9 : Fin 176).val = 9 := rfl
@[simp] theorem fin10 : (10 : Fin 176).val = 10 := rfl
@[simp] theorem fin11 : (11 : Fin 176).val = 11 := rfl
@[simp] theorem fin12 : (12 : Fin 176).val = 12 := rfl
@[simp] theorem fin13 : (13 : Fin 176).val = 13 := rfl
@[simp] theorem fin14 : (14 : Fin 176).val = 14 := rfl
@[simp] theorem fin15 : (15 : Fin 176).val = 15 := rfl
@[simp] theorem fin16 : (16 : Fin 176).val = 16 := rfl
@[simp] theorem fin17 : (17 : Fin 176).val = 17 := rfl
@[simp] theorem fin18 : (18 : Fin 176).val = 18 := rfl
@[simp] theorem fin19 : (19 : Fin 176).val = 19 := rfl
@[simp] theorem fin20 : (20 : Fin 176).val = 20 := rfl
@[simp] theorem fin21 : (21 : Fin 176).val = 21 := rfl
@[simp] theorem fin22 : (22 : Fin 176).val = 22 := rfl
@[simp] theorem fin23 : (23 : Fin 176).val = 23 := rfl
@[simp] theorem fin24 : (24 : Fin 176).val = 24 := rfl
@[simp] theorem fin25 : (25 : Fin 176).val = 25 := rfl
@[simp] theorem fin26 : (26 : Fin 176).val = 26 := rfl
@[simp] theorem fin27 : (27 : Fin 176).val = 27 := rfl
@[simp] theorem fin28 : (28 : Fin 176).val = 28 := rfl
@[simp] theorem fin29 : (29 : Fin 176).val = 29 := rfl
@[simp] theorem fin30 : (30 : Fin 176).val = 30 := rfl
@[simp] theorem fin31 : (31 : Fin 176).val = 31 := rfl
@[simp] theorem fin32 : (32 : Fin 176).val = 32 := rfl
@[simp] theorem fin33 : (33 : Fin 176).val = 33 := rfl
@[simp] theorem fin34 : (34 : Fin 176).val = 34 := rfl
@[simp] theorem fin35 : (35 : Fin 176).val = 35 := rfl
@[simp] theorem fin36 : (36 : Fin 176).val = 36 := rfl
@[simp] theorem fin37 : (37 : Fin 176).val = 37 := rfl
@[simp] theorem fin38 : (38 : Fin 176).val = 38 := rfl
@[simp] theorem fin39 : (39 : Fin 176).val = 39 := rfl
@[simp] theorem fin40 : (40 : Fin 176).val = 40 := rfl
@[simp] theorem fin41 : (41 : Fin 176).val = 41 := rfl
@[simp] theorem fin42 : (42 : Fin 176).val = 42 := rfl
@[simp] theorem fin43 : (43 : Fin 176).val = 43 := rfl
@[simp] theorem fin44 : (44 : Fin 176).val = 44 := rfl
@[simp] theorem fin45 : (45 : Fin 176).val = 45 := rfl
@[simp] theorem fin46 : (46 : Fin 176).val = 46 := rfl
@[simp] theorem fin47 : (47 : Fin 176).val = 47 := rfl
@[simp] theorem fin48 : (48 : Fin 176).val = 48 := rfl
@[simp] theorem fin49 : (49 : Fin 176).val = 49 := rfl
@[simp] theorem fin50 : (50 : Fin 176).val = 50 := rfl
@[simp] theorem fin51 : (51 : Fin 176).val = 51 := rfl
@[simp] theorem fin52 : (52 : Fin 176).val = 52 := rfl
@[simp] theorem fin53 : (53 : Fin 176).val = 53 := rfl
@[simp] theorem fin54 : (54 : Fin 176).val = 54 := rfl
@[simp] theorem fin55 : (55 : Fin 176).val = 55 := rfl
@[simp] theorem fin56 : (56 : Fin 176).val = 56 := rfl
@[simp] theorem fin57 : (57 : Fin 176).val = 57 := rfl
@[simp] theorem fin58 : (58 : Fin 176).val = 58 := rfl
@[simp] theorem fin59 : (59 : Fin 176).val = 59 := rfl
@[simp] theorem fin60 : (60 : Fin 176).val = 60 := rfl
@[simp] theorem fin61 : (61 : Fin 176).val = 61 := rfl
@[simp] theorem fin62 : (62 : Fin 176).val = 62 := rfl
@[simp] theorem fin63 : (63 : Fin 176).val = 63 := rfl
@[simp] theorem fin64 : (64 : Fin 176).val = 64 := rfl
@[simp] theorem fin65 : (65 : Fin 176).val = 65 := rfl
@[simp] theorem fin66 : (66 : Fin 176).val = 66 := rfl
@[simp] theorem fin67 : (67 : Fin 176).val = 67 := rfl
@[simp] theorem fin68 : (68 : Fin 176).val = 68 := rfl
@[simp] theorem fin69 : (69 : Fin 176).val = 69 := rfl
@[simp] theorem fin70 : (70 : Fin 176).val = 70 := rfl
@[simp] theorem fin71 : (71 : Fin 176).val = 71 := rfl
@[simp] theorem fin72 : (72 : Fin 176).val = 72 := rfl
@[simp] theorem fin73 : (73 : Fin 176).val = 73 := rfl
@[simp] theorem fin74 : (74 : Fin 176).val = 74 := rfl
@[simp] theorem fin75 : (75 : Fin 176).val = 75 := rfl
@[simp] theorem fin76 : (76 : Fin 176).val = 76 := rfl
@[simp] theorem fin77 : (77 : Fin 176).val = 77 := rfl
@[simp] theorem fin78 : (78 : Fin 176).val = 78 := rfl
@[simp] theorem fin79 : (79 : Fin 176).val = 79 := rfl
@[simp] theorem fin80 : (80 : Fin 176).val = 80 := rfl
@[simp] theorem fin81 : (81 : Fin 176).val = 81 := rfl
@[simp] theorem fin82 : (82 : Fin 176).val = 82 := rfl
@[simp] theorem fin83 : (83 : Fin 176).val = 83 := rfl
@[simp] theorem fin84 : (84 : Fin 176).val = 84 := rfl
@[simp] theorem fin85 : (85 : Fin 176).val = 85 := rfl
@[simp] theorem fin86 : (86 : Fin 176).val = 86 := rfl
@[simp] theorem fin87 : (87 : Fin 176).val = 87 := rfl
@[simp] theorem fin88 : (88 : Fin 176).val = 88 := rfl
@[simp] theorem fin89 : (89 : Fin 176).val = 89 := rfl
@[simp] theorem fin90 : (90 : Fin 176).val = 90 := rfl
@[simp] theorem fin91 : (91 : Fin 176).val = 91 := rfl
@[simp] theorem fin92 : (92 : Fin 176).val = 92 := rfl
@[simp] theorem fin93 : (93 : Fin 176).val = 93 := rfl
@[simp] theorem fin94 : (94 : Fin 176).val = 94 := rfl
@[simp] theorem fin95 : (95 : Fin 176).val = 95 := rfl
@[simp] theorem fin96 : (96 : Fin 176).val = 96 := rfl
@[simp] theorem fin97 : (97 : Fin 176).val = 97 := rfl
@[simp] theorem fin98 : (98 : Fin 176).val = 98 := rfl
@[simp] theorem fin99 : (99 : Fin 176).val = 99 := rfl
@[simp] theorem fin100 : (100 : Fin 176).val = 100 := rfl
@[simp] theorem fin101 : (101 : Fin 176).val = 101 := rfl
@[simp] theorem fin102 : (102 : Fin 176).val = 102 := rfl
@[simp] theorem fin103 : (103 : Fin 176).val = 103 := rfl
@[simp] theorem fin104 : (104 : Fin 176).val = 104 := rfl
@[simp] theorem fin105 : (105 : Fin 176).val = 105 := rfl
@[simp] theorem fin106 : (106 : Fin 176).val = 106 := rfl
@[simp] theorem fin107 : (107 : Fin 176).val = 107 := rfl
@[simp] theorem fin108 : (108 : Fin 176).val = 108 := rfl
@[simp] theorem fin109 : (109 : Fin 176).val = 109 := rfl
@[simp] theorem fin110 : (110 : Fin 176).val = 110 := rfl
@[simp] theorem fin111 : (111 : Fin 176).val = 111 := rfl
@[simp] theorem fin112 : (112 : Fin 176).val = 112 := rfl
@[simp] theorem fin113 : (113 : Fin 176).val = 113 := rfl
@[simp] theorem fin114 : (114 : Fin 176).val = 114 := rfl
@[simp] theorem fin115 : (115 : Fin 176).val = 115 := rfl
@[simp] theorem fin116 : (116 : Fin 176).val = 116 := rfl
@[simp] theorem fin117 : (117 : Fin 176).val = 117 := rfl
@[simp] theorem fin118 : (118 : Fin 176).val = 118 := rfl
@[simp] theorem fin119 : (119 : Fin 176).val = 119 := rfl
@[simp] theorem fin120 : (120 : Fin 176).val = 120 := rfl
@[simp] theorem fin121 : (121 : Fin 176).val = 121 := rfl
@[simp] theorem fin122 : (122 : Fin 176).val = 122 := rfl
@[simp] theorem fin123 : (123 : Fin 176).val = 123 := rfl
@[simp] theorem fin124 : (124 : Fin 176).val = 124 := rfl
@[simp] theorem fin125 : (125 : Fin 176).val = 125 := rfl
@[simp] theorem fin126 : (126 : Fin 176).val = 126 := rfl
@[simp] theorem fin127 : (127 : Fin 176).val = 127 := rfl
@[simp] theorem fin128 : (128 : Fin 176).val = 128 := rfl
@[simp] theorem fin129 : (129 : Fin 176).val = 129 := rfl
@[simp] theorem fin130 : (130 : Fin 176).val = 130 := rfl
@[simp] theorem fin131 : (131 : Fin 176).val = 131 := rfl
@[simp] theorem fin132 : (132 : Fin 176).val = 132 := rfl
@[simp] theorem fin133 : (133 : Fin 176).val = 133 := rfl
@[simp] theorem fin134 : (134 : Fin 176).val = 134 := rfl
@[simp] theorem fin135 : (135 : Fin 176).val = 135 := rfl
@[simp] theorem fin136 : (136 : Fin 176).val = 136 := rfl
@[simp] theorem fin137 : (137 : Fin 176).val = 137 := rfl
@[simp] theorem fin138 : (138 : Fin 176).val = 138 := rfl
@[simp] theorem fin139 : (139 : Fin 176).val = 139 := rfl
@[simp] theorem fin140 : (140 : Fin 176).val = 140 := rfl
@[simp] theorem fin141 : (141 : Fin 176).val = 141 := rfl
@[simp] theorem fin142 : (142 : Fin 176).val = 142 := rfl
@[simp] theorem fin143 : (143 : Fin 176).val = 143 := rfl
@[simp] theorem fin144 : (144 : Fin 176).val = 144 := rfl
@[simp] theorem fin145 : (145 : Fin 176).val = 145 := rfl
@[simp] theorem fin146 : (146 : Fin 176).val = 146 := rfl
@[simp] theorem fin147 : (147 : Fin 176).val = 147 := rfl
@[simp] theorem fin148 : (148 : Fin 176).val = 148 := rfl
@[simp] theorem fin149 : (149 : Fin 176).val = 149 := rfl
@[simp] theorem fin150 : (150 : Fin 176).val = 150 := rfl
@[simp] theorem fin151 : (151 : Fin 176).val = 151 := rfl
@[simp] theorem fin152 : (152 : Fin 176).val = 152 := rfl
@[simp] theorem fin153 : (153 : Fin 176).val = 153 := rfl
@[simp] theorem fin154 : (154 : Fin 176).val = 154 := rfl
@[simp] theorem fin155 : (155 : Fin 176).val = 155 := rfl
@[simp] theorem fin156 : (156 : Fin 176).val = 156 := rfl
@[simp] theorem fin157 : (157 : Fin 176).val = 157 := rfl
@[simp] theorem fin158 : (158 : Fin 176).val = 158 := rfl
@[simp] theorem fin159 : (159 : Fin 176).val = 159 := rfl
@[simp] theorem fin160 : (160 : Fin 176).val = 160 := rfl
@[simp] theorem fin161 : (161 : Fin 176).val = 161 := rfl
@[simp] theorem fin162 : (162 : Fin 176).val = 162 := rfl
@[simp] theorem fin163 : (163 : Fin 176).val = 163 := rfl
@[simp] theorem fin164 : (164 : Fin 176).val = 164 := rfl
@[simp] theorem fin165 : (165 : Fin 176).val = 165 := rfl
@[simp] theorem fin166 : (166 : Fin 176).val = 166 := rfl
@[simp] theorem fin167 : (167 : Fin 176).val = 167 := rfl
@[simp] theorem fin168 : (168 : Fin 176).val = 168 := rfl
@[simp] theorem fin169 : (169 : Fin 176).val = 169 := rfl
@[simp] theorem fin170 : (170 : Fin 176).val = 170 := rfl
@[simp] theorem fin171 : (171 : Fin 176).val = 171 := rfl
@[simp] theorem fin172 : (172 : Fin 176).val = 172 := rfl
@[simp] theorem fin173 : (173 : Fin 176).val = 173 := rfl
@[simp] theorem fin174 : (174 : Fin 176).val = 174 := rfl
@[simp] theorem fin175 : (175 : Fin 176).val = 175 := rfl

def again (s : Cpu) := s.setRipChecked (s.rip + BitVec.ofNat 64 5 + (-314))

def effectWith (back : Cpu → Cpu) (i : Fin 176) (s : Cpu) : Cpu :=
  match i.val / 16 with
  | 0 => match i.val with
    | 0 => (s.push .q s.regs.rbx).setRip (s.rip+1)
    | 1 => (s.push .q s.regs.rbp).setRip (s.rip+1)
    | 2 => (s.push .q s.regs.r12).setRip (s.rip+2)
    | 3 => (s.push .q s.regs.r13).setRip (s.rip+2)
    | 4 => (s.push .q s.regs.r14).setRip (s.rip+2)
    | 5 => (s.push .q s.regs.r15).setRip (s.rip+2)
    | 6 => ((s.setFlags (Flags.sub .q s.regs.rsp 72 s.flags)).setReg .q .rsp (s.regs.rsp-72)).setRip (s.rip+4)
    | 7 => (s.setReg .q .r15 s.regs.rdi).setRip (s.rip+3)
    | 8 => (s.setReg .q .r13 s.regs.rdx).setRip (s.rip+3)
    | 9 => load s .rbx (s.regs.rsi) 3
    | 10 => load s .rbp (s.regs.rsi+8) 4
    | 11 => ((s.setFlags (Flags.add .q s.regs.rbp s.regs.r15 s.flags)).setReg .q .rbp (s.regs.rbp+s.regs.r15)).setRip (s.rip+3)
    | 12 => load s .rax (s.regs.rbp+24) 4
    | 13 => store s (s.regs.rsp) s.regs.rax 4
    | 14 => load s .rax (s.regs.rbp+16) 4
    | 15 => store s (s.regs.rsp+8) s.regs.rax 5
    | _ => s
  | 1 => match i.val with
    | 16 => (s.undefBit.2.setFlags (Flags.logic .q ((s.mem.readSize .q (s.regs.rsp)) &&& 32) s.undefBit.1 s.flags)).setRip (s.rip+8)
    | 17 => if Cc.eval .e s.flags then s.setRipChecked (s.rip+2+50) else s.setRip (s.rip+2)
    | 18 => (s.setFlags (Flags.sub .q (s.mem.readSize .q (s.regs.rsp+8)) 0 s.flags)).setRip (s.rip+6)
    | 19 => if Cc.eval .e s.flags then s.setRipChecked (s.rip+2+29) else s.setRip (s.rip+2)
    | 20 => load s .rdi (s.regs.r15+1504) 7
    | 21 => ((s.setFlags (Flags.add .q s.regs.rdi s.regs.r15 s.flags)).setReg .q .rdi (s.regs.rdi+s.regs.r15)).setRip (s.rip+3)
    | 22 => (s.setReg .q .rsi (s.regs.rsp+8)).setRip (s.rip+5)
    | 23 => callEffect (-32117) s
    | 24 => (s.undefBit.2.setFlags (Flags.logic .q s.regs.rax s.undefBit.1 s.flags)).setRip (s.rip+3)
    | 25 => if Cc.eval .ne s.flags then s.setRipChecked (s.rip+6+615) else s.setRip (s.rip+6)
    | 26 => store (s.undefBit.2.setFlags (Flags.logic .q ((s.mem.readSize .q (s.regs.rsp)) ||| 256) s.undefBit.1 s.flags)) (s.regs.rsp) ((s.mem.readSize .q (s.regs.rsp)) ||| 256) 8
    | 27 => s.setRipChecked (s.rip+5+(598))
    | 28 => (s.undefBit.2.setFlags (Flags.logic .q ((s.mem.readSize .q (s.regs.rsp)) &&& 2) s.undefBit.1 s.flags)).setRip (s.rip+8)
    | 29 => if Cc.eval .e s.flags then s.setRipChecked (s.rip+6+130) else s.setRip (s.rip+6)
    | 30 => (s.setReg .d .rdi 3).setRip (s.rip+5)
    | 31 => (s.setReg .d .rsi 32).setRip (s.rip+5)
    | _ => s
  | 2 => match i.val with
    | 32 => store s (s.regs.rsp+32) s.regs.rdi 5
    | 33 => store s (s.regs.rsp+40) s.regs.rsi 5
    | 34 => load s .rdi (s.regs.r15+1504) 7
    | 35 => ((s.setFlags (Flags.add .q s.regs.rdi s.regs.r15 s.flags)).setReg .q .rdi (s.regs.rdi+s.regs.r15)).setRip (s.rip+3)
    | 36 => (s.setReg .q .rsi (s.regs.rsp+32)).setRip (s.rip+5)
    | 37 => (s.setReg .q .rdx (s.regs.rsp+48)).setRip (s.rip+5)
    | 38 => callEffect (-32358) s
    | 39 => (s.undefBit.2.setFlags (Flags.logic .q s.regs.rax s.undefBit.1 s.flags)).setRip (s.rip+3)
    | 40 => if Cc.eval .ne s.flags then s.setRipChecked (s.rip+2+17) else s.setRip (s.rip+2)
    | 41 => load s .rax (s.regs.r15+1504) 7
    | 42 => ((s.setFlags (Flags.add .q s.regs.rax s.regs.r15 s.flags)).setReg .q .rax (s.regs.rax+s.regs.r15)).setRip (s.rip+3)
    | 43 => ((s.setFlags (Flags.add .q s.regs.rax (s.mem.readSize .q (s.regs.rsp+48)) s.flags)).setReg .q .rax (s.regs.rax+(s.mem.readSize .q (s.regs.rsp+48)))).setRip (s.rip+5)
    | 44 => s.setRipChecked (s.rip+2+(2))
    | 45 => zero s .rax 2
    | 46 => (s.undefBit.2.setFlags (Flags.logic .q s.regs.rax s.undefBit.1 s.flags)).setRip (s.rip+3)
    | 47 => if Cc.eval .e s.flags then s.setRipChecked (s.rip+6+510) else s.setRip (s.rip+6)
    | _ => s
  | 3 => match i.val with
    | 48 => (s.setReg .q .r12 s.regs.rax).setRip (s.rip+3)
    | 49 => store s (s.regs.r12+16) s.regs.rbx 5
    | 50 => (s.setReg .q .rax s.regs.rbp).setRip (s.rip+3)
    | 51 => ((s.setFlags (Flags.sub .q s.regs.rax s.regs.r15 s.flags)).setReg .q .rax (s.regs.rax-s.regs.r15)).setRip (s.rip+3)
    | 52 => store s (s.regs.rsp+40) s.regs.rax 5
    | 53 => (s.setReg .q .rdi s.regs.r15).setRip (s.rip+3)
    | 54 => (s.setReg .q .rsi (s.regs.rsp+40)).setRip (s.rip+5)
    | 55 => (s.setReg .q .rdx (s.regs.rsp+48)).setRip (s.rip+5)
    | 56 => callEffect (-79868) s
    | 57 => load s .rax (s.regs.rsp+48) 5
    | 58 => store s (s.regs.r12+24) s.regs.rax 5
    | 59 => store (s.undefBit.2.setFlags (Flags.logic .q ((s.mem.readSize .q (s.regs.rsp)) &&& (-3)) s.undefBit.1 s.flags)) (s.regs.rsp) ((s.mem.readSize .q (s.regs.rsp)) &&& (-3)) 5
    | 60 => (s.setFlags (Flags.sub .q (s.mem.readSize .q (s.regs.rsp+8)) 0 s.flags)).setRip (s.rip+6)
    | 61 => if Cc.eval .e s.flags then s.setRipChecked (s.rip+6+442) else s.setRip (s.rip+6)
    | 62 => load s .rcx (s.regs.rbp+88) 4
    | 63 => (s.setFlags (Flags.sub .q s.regs.rcx (-1) s.flags)).setRip (s.rip+4)
    | _ => s
  | 4 => match i.val with
    | 64 => if Cc.eval .e s.flags then s.setRipChecked (s.rip+6+300) else s.setRip (s.rip+6)
    | 65 => load s .rax (s.regs.r15+1288) 7
    | 66 => ((s.setFlags (Flags.sub .q s.regs.rax (s.mem.readSize .q (s.regs.rbp+360)) s.flags)).setReg .q .rax (s.regs.rax-(s.mem.readSize .q (s.regs.rbp+360)))).setRip (s.rip+7)
    | 67 => if Cc.eval .be s.flags then s.setRipChecked (s.rip+6+408) else s.setRip (s.rip+6)
    | 68 => load s .rdx (s.regs.r15+s.regs.rcx+8) 5
    | 69 => ((s.setFlags (Flags.sub .q s.regs.rdx (s.mem.readSize .q (s.regs.r15+s.regs.rcx+16)) s.flags)).setReg .q .rdx (s.regs.rdx-(s.mem.readSize .q (s.regs.r15+s.regs.rcx+16)))).setRip (s.rip+5)
    | 70 => (s.setFlags (Flags.sub .q s.regs.rax s.regs.rdx s.flags)).setRip (s.rip+3)
    | 71 => (s.setReg .q .rax (if Cc.eval .a s.flags then s.regs.rdx else s.regs.rax)).setRip (s.rip+4)
    | 72 => (s.setReg .d .rdx 16384).setRip (s.rip+5)
    | 73 => (s.setFlags (Flags.sub .q s.regs.rax s.regs.rdx s.flags)).setRip (s.rip+3)
    | 74 => (s.setReg .q .rax (if Cc.eval .a s.flags then s.regs.rdx else s.regs.rax)).setRip (s.rip+4)
    | 75 => store s (s.regs.rsp+16) s.regs.rax 5
    | 76 => load s .rdi (s.regs.r15+1504) 7
    | 77 => ((s.setFlags (Flags.add .q s.regs.rdi s.regs.r15 s.flags)).setReg .q .rdi (s.regs.rdi+s.regs.r15)).setRip (s.rip+3)
    | 78 => (s.setReg .q .rsi (s.regs.rsp+32)).setRip (s.rip+5)
    | 79 => callEffect (-32575) s
    | _ => s
  | 5 => match i.val with
    | 80 => load s .rax (s.regs.rsp+32) 5
    | 81 => (s.setFlags (Flags.sub .q s.regs.rax 40 s.flags)).setRip (s.rip+4)
    | 82 => if Cc.eval .be s.flags then s.setRipChecked (s.rip+6+343) else s.setRip (s.rip+6)
    | 83 => ((s.setFlags (Flags.sub .q s.regs.rax 40 s.flags)).setReg .q .rax (s.regs.rax-40)).setRip (s.rip+4)
    | 84 => load s .rcx (s.regs.rsp+16) 5
    | 85 => (s.setFlags (Flags.sub .q s.regs.rcx s.regs.rax s.flags)).setRip (s.rip+3)
    | 86 => (s.setReg .q .rcx (if Cc.eval .a s.flags then s.regs.rax else s.regs.rcx)).setRip (s.rip+4)
    | 87 => store s (s.regs.rsp+16) s.regs.rcx 5
    | 88 => (s.setReg .q .rsi (s.regs.rcx+39)).setRip (s.rip+4)
    | 89 => ((s.undefBit.2.setFlags (Flags.logic .q (s.regs.rsi &&& (-8)) s.undefBit.1 s.flags)).setReg .q .rsi (s.regs.rsi &&& (-8))).setRip (s.rip+4)
    | 90 => (s.setReg .d .rdi 4).setRip (s.rip+5)
    | 91 => store s (s.regs.rsp+32) s.regs.rdi 5
    | 92 => store s (s.regs.rsp+40) s.regs.rsi 5
    | 93 => load s .rdi (s.regs.r15+1504) 7
    | 94 => ((s.setFlags (Flags.add .q s.regs.rdi s.regs.r15 s.flags)).setReg .q .rdi (s.regs.rdi+s.regs.r15)).setRip (s.rip+3)
    | 95 => (s.setReg .q .rsi (s.regs.rsp+32)).setRip (s.rip+5)
    | _ => s
  | 6 => match i.val with
    | 96 => (s.setReg .q .rdx (s.regs.rsp+48)).setRip (s.rip+5)
    | 97 => callEffect (-32627) s
    | 98 => (s.undefBit.2.setFlags (Flags.logic .q s.regs.rax s.undefBit.1 s.flags)).setRip (s.rip+3)
    | 99 => if Cc.eval .ne s.flags then s.setRipChecked (s.rip+2+17) else s.setRip (s.rip+2)
    | 100 => load s .rax (s.regs.r15+1504) 7
    | 101 => ((s.setFlags (Flags.add .q s.regs.rax s.regs.r15 s.flags)).setReg .q .rax (s.regs.rax+s.regs.r15)).setRip (s.rip+3)
    | 102 => ((s.setFlags (Flags.add .q s.regs.rax (s.mem.readSize .q (s.regs.rsp+48)) s.flags)).setReg .q .rax (s.regs.rax+(s.mem.readSize .q (s.regs.rsp+48)))).setRip (s.rip+5)
    | 103 => s.setRipChecked (s.rip+2+(2))
    | 104 => zero s .rax 2
    | 105 => (s.undefBit.2.setFlags (Flags.logic .q s.regs.rax s.undefBit.1 s.flags)).setRip (s.rip+3)
    | 106 => if Cc.eval .e s.flags then s.setRipChecked (s.rip+6+241) else s.setRip (s.rip+6)
    | 107 => (s.setReg .q .r12 s.regs.rax).setRip (s.rip+3)
    | 108 => load s .rax (s.regs.rsp+8) 5
    | 109 => store s (s.regs.r12+16) s.regs.rax 5
    | 110 => load s .rax (s.regs.rsp+16) 5
    | 111 => store s (s.regs.r12+24) s.regs.rax 5
    | _ => s
  | 7 => match i.val with
    | 112 => (s.setReg .q .rdi s.regs.rbp).setRip (s.rip+3)
    | 113 => (s.setReg .q .rsi (s.regs.r12+32)).setRip (s.rip+5)
    | 114 => load s .rdx (s.regs.rsp+16) 5
    | 115 => load s .rax (s.regs.rdi+88) 4
    | 116 => ((s.setFlags (Flags.sub .q s.regs.rdi s.regs.r15 s.flags)).setReg .q .rdi (s.regs.rdi-s.regs.r15)).setRip (s.rip+3)
    | 117 => store s (s.regs.rsp+32) s.regs.rax 5
    | 118 => store s (s.regs.rsp+40) s.regs.rdx 5
    | 119 => store s (s.regs.rsp+48) s.regs.rdi 5
    | 120 => (s.setReg .q .rdx s.regs.rsi).setRip (s.rip+3)
    | 121 => ((s.undefBit.2.setFlags (Flags.logic .q (s.regs.rsi &&& 7) s.undefBit.1 s.flags)).setReg .q .rsi (s.regs.rsi &&& 7)).setRip (s.rip+4)
    | 122 => store s (s.regs.rsp+56) s.regs.rsi 5
    | 123 => ((s.undefBit.2.setFlags (Flags.logic .q (s.regs.rdx &&& (-8)) s.undefBit.1 s.flags)).setReg .q .rdx (s.regs.rdx &&& (-8))).setRip (s.rip+4)
    | 124 => (s.setReg .q .rdi s.regs.r15).setRip (s.rip+3)
    | 125 => (s.setReg .q .rsi (s.regs.rsp+32)).setRip (s.rip+5)
    | 126 => callEffect (-70731) s
    | 127 => load s .rax (s.regs.rsp+40) 5
    | _ => s
  | 8 => match i.val with
    | 128 => load s .rax (s.regs.rsp+16) 5
    | 129 => store (s.setFlags (Flags.add .q (s.mem.readSize .q (s.regs.rbp+360)) s.regs.rax s.flags)) (s.regs.rbp+360) ((s.mem.readSize .q (s.regs.rbp+360)) + s.regs.rax) 7
    | 130 => back s
    | 131 => (s.undefBit.2.setFlags (Flags.logic .q ((s.mem.readSize .q (s.regs.rsp)) &&& 8) s.undefBit.1 s.flags)).setRip (s.rip+8)
    | 132 => if Cc.eval .e s.flags then s.setRipChecked (s.rip+2+98) else s.setRip (s.rip+2)
    | 133 => (s.undefBit.2.setFlags (Flags.logic .q ((s.mem.readSize .q (s.regs.rsp)) &&& 16) s.undefBit.1 s.flags)).setRip (s.rip+8)
    | 134 => if Cc.eval .ne s.flags then s.setRipChecked (s.rip+2+88) else s.setRip (s.rip+2)
    | 135 => (s.setReg .d .rdi 5).setRip (s.rip+5)
    | 136 => (s.setReg .d .rsi 24).setRip (s.rip+5)
    | 137 => store s (s.regs.rsp+32) s.regs.rdi 5
    | 138 => store s (s.regs.rsp+40) s.regs.rsi 5
    | 139 => load s .rdi (s.regs.r15+1504) 7
    | 140 => ((s.setFlags (Flags.add .q s.regs.rdi s.regs.r15 s.flags)).setReg .q .rdi (s.regs.rdi+s.regs.r15)).setRip (s.rip+3)
    | 141 => (s.setReg .q .rsi (s.regs.rsp+32)).setRip (s.rip+5)
    | 142 => (s.setReg .q .rdx (s.regs.rsp+48)).setRip (s.rip+5)
    | 143 => callEffect (-32834) s
    | _ => s
  | 9 => match i.val with
    | 144 => (s.undefBit.2.setFlags (Flags.logic .q s.regs.rax s.undefBit.1 s.flags)).setRip (s.rip+3)
    | 145 => if Cc.eval .ne s.flags then s.setRipChecked (s.rip+2+17) else s.setRip (s.rip+2)
    | 146 => load s .rax (s.regs.r15+1504) 7
    | 147 => ((s.setFlags (Flags.add .q s.regs.rax s.regs.r15 s.flags)).setReg .q .rax (s.regs.rax+s.regs.r15)).setRip (s.rip+3)
    | 148 => ((s.setFlags (Flags.add .q s.regs.rax (s.mem.readSize .q (s.regs.rsp+48)) s.flags)).setReg .q .rax (s.regs.rax+(s.mem.readSize .q (s.regs.rsp+48)))).setRip (s.rip+5)
    | 149 => s.setRipChecked (s.rip+2+(2))
    | 150 => zero s .rax 2
    | 151 => (s.undefBit.2.setFlags (Flags.logic .q s.regs.rax s.undefBit.1 s.flags)).setRip (s.rip+3)
    | 152 => if Cc.eval .e s.flags then s.setRipChecked (s.rip+2+38) else s.setRip (s.rip+2)
    | 153 => load s .rcx (s.regs.rsp+8) 5
    | 154 => store s (s.regs.rax+16) s.regs.rcx 4
    | 155 => store (s.undefBit.2.setFlags (Flags.logic .q ((s.mem.readSize .q (s.regs.rsp)) ||| 16) s.undefBit.1 s.flags)) (s.regs.rsp) ((s.mem.readSize .q (s.regs.rsp)) ||| 16) 5
    | 156 => load s .rax (s.regs.rsp) 4
    | 157 => ((s.undefBit.2.setFlags (Flags.logic .d (s.regs.rax &&& 80) s.undefBit.1 s.flags)).setReg .d .rax (s.regs.rax &&& 80)).setRip (s.rip+3)
    | 158 => (s.setFlags (Flags.sub .d (Value.trunc .d s.regs.rax) 80 s.flags)).setRip (s.rip+3)
    | 159 => if Cc.eval .ne s.flags then s.setRipChecked (s.rip+2+8) else s.setRip (s.rip+2)
    | _ => s
  | _ => match i.val with
    | 160 => store (s.undefBit.2.setFlags (Flags.logic .q ((s.mem.readSize .q (s.regs.rsp)) ||| 256) s.undefBit.1 s.flags)) (s.regs.rsp) ((s.mem.readSize .q (s.regs.rsp)) ||| 256) 8
    | 161 => zero s .rax 2
    | 162 => s.setRipChecked (s.rip+2+(5))
    | 163 => (s.setReg .d .rax 1).setRip (s.rip+5)
    | 164 => store s (s.regs.r13) s.regs.rax 4
    | 165 => load s .rax (s.regs.rsp) 4
    | 166 => store s (s.regs.rbp+24) s.regs.rax 4
    | 167 => zero s .rax 2
    | 168 => ((s.setFlags (Flags.add .q s.regs.rsp 72 s.flags)).setReg .q .rsp (s.regs.rsp+72)).setRip (s.rip+4)
    | 169 => ((s.setReg .q .rsp (s.regs.rsp+8)).setReg .q .r15 (s.mem.readSize .q s.regs.rsp)).setRip (s.rip+2)
    | 170 => ((s.setReg .q .rsp (s.regs.rsp+8)).setReg .q .r14 (s.mem.readSize .q s.regs.rsp)).setRip (s.rip+2)
    | 171 => ((s.setReg .q .rsp (s.regs.rsp+8)).setReg .q .r13 (s.mem.readSize .q s.regs.rsp)).setRip (s.rip+2)
    | 172 => ((s.setReg .q .rsp (s.regs.rsp+8)).setReg .q .r12 (s.mem.readSize .q s.regs.rsp)).setRip (s.rip+2)
    | 173 => ((s.setReg .q .rsp (s.regs.rsp+8)).setReg .q .rbp (s.mem.readSize .q s.regs.rsp)).setRip (s.rip+1)
    | 174 => ((s.setReg .q .rsp (s.regs.rsp+8)).setReg .q .rbx (s.mem.readSize .q s.regs.rsp)).setRip (s.rip+1)
    | _ => (s.setReg .q .rsp (s.regs.rsp+8)).setRip (s.mem.readSize .q s.regs.rsp)

abbrev effect := effectWith again

end Libp2p.QuicEmit.X86_64
