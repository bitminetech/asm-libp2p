import Proofs.HandleX86_64Steps
import Proofs.OnStreamCloseX86_64Steps
import Proofs.VarintPutX86_64
import Models.YamuxEmitX86_64
import Proofs.ShellSizeX86_64Steps
import Proofs.ShellAddressX86_64Steps

namespace Libp2p.YamuxEmit.X86_64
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
@[simp] theorem fin0 : (0 : Fin 231).val = 0 := rfl
@[simp] theorem fin1 : (1 : Fin 231).val = 1 := rfl
@[simp] theorem fin2 : (2 : Fin 231).val = 2 := rfl
@[simp] theorem fin3 : (3 : Fin 231).val = 3 := rfl
@[simp] theorem fin4 : (4 : Fin 231).val = 4 := rfl
@[simp] theorem fin5 : (5 : Fin 231).val = 5 := rfl
@[simp] theorem fin6 : (6 : Fin 231).val = 6 := rfl
@[simp] theorem fin7 : (7 : Fin 231).val = 7 := rfl
@[simp] theorem fin8 : (8 : Fin 231).val = 8 := rfl
@[simp] theorem fin9 : (9 : Fin 231).val = 9 := rfl
@[simp] theorem fin10 : (10 : Fin 231).val = 10 := rfl
@[simp] theorem fin11 : (11 : Fin 231).val = 11 := rfl
@[simp] theorem fin12 : (12 : Fin 231).val = 12 := rfl
@[simp] theorem fin13 : (13 : Fin 231).val = 13 := rfl
@[simp] theorem fin14 : (14 : Fin 231).val = 14 := rfl
@[simp] theorem fin15 : (15 : Fin 231).val = 15 := rfl
@[simp] theorem fin16 : (16 : Fin 231).val = 16 := rfl
@[simp] theorem fin17 : (17 : Fin 231).val = 17 := rfl
@[simp] theorem fin18 : (18 : Fin 231).val = 18 := rfl
@[simp] theorem fin19 : (19 : Fin 231).val = 19 := rfl
@[simp] theorem fin20 : (20 : Fin 231).val = 20 := rfl
@[simp] theorem fin21 : (21 : Fin 231).val = 21 := rfl
@[simp] theorem fin22 : (22 : Fin 231).val = 22 := rfl
@[simp] theorem fin23 : (23 : Fin 231).val = 23 := rfl
@[simp] theorem fin24 : (24 : Fin 231).val = 24 := rfl
@[simp] theorem fin25 : (25 : Fin 231).val = 25 := rfl
@[simp] theorem fin26 : (26 : Fin 231).val = 26 := rfl
@[simp] theorem fin27 : (27 : Fin 231).val = 27 := rfl
@[simp] theorem fin28 : (28 : Fin 231).val = 28 := rfl
@[simp] theorem fin29 : (29 : Fin 231).val = 29 := rfl
@[simp] theorem fin30 : (30 : Fin 231).val = 30 := rfl
@[simp] theorem fin31 : (31 : Fin 231).val = 31 := rfl
@[simp] theorem fin32 : (32 : Fin 231).val = 32 := rfl
@[simp] theorem fin33 : (33 : Fin 231).val = 33 := rfl
@[simp] theorem fin34 : (34 : Fin 231).val = 34 := rfl
@[simp] theorem fin35 : (35 : Fin 231).val = 35 := rfl
@[simp] theorem fin36 : (36 : Fin 231).val = 36 := rfl
@[simp] theorem fin37 : (37 : Fin 231).val = 37 := rfl
@[simp] theorem fin38 : (38 : Fin 231).val = 38 := rfl
@[simp] theorem fin39 : (39 : Fin 231).val = 39 := rfl
@[simp] theorem fin40 : (40 : Fin 231).val = 40 := rfl
@[simp] theorem fin41 : (41 : Fin 231).val = 41 := rfl
@[simp] theorem fin42 : (42 : Fin 231).val = 42 := rfl
@[simp] theorem fin43 : (43 : Fin 231).val = 43 := rfl
@[simp] theorem fin44 : (44 : Fin 231).val = 44 := rfl
@[simp] theorem fin45 : (45 : Fin 231).val = 45 := rfl
@[simp] theorem fin46 : (46 : Fin 231).val = 46 := rfl
@[simp] theorem fin47 : (47 : Fin 231).val = 47 := rfl
@[simp] theorem fin48 : (48 : Fin 231).val = 48 := rfl
@[simp] theorem fin49 : (49 : Fin 231).val = 49 := rfl
@[simp] theorem fin50 : (50 : Fin 231).val = 50 := rfl
@[simp] theorem fin51 : (51 : Fin 231).val = 51 := rfl
@[simp] theorem fin52 : (52 : Fin 231).val = 52 := rfl
@[simp] theorem fin53 : (53 : Fin 231).val = 53 := rfl
@[simp] theorem fin54 : (54 : Fin 231).val = 54 := rfl
@[simp] theorem fin55 : (55 : Fin 231).val = 55 := rfl
@[simp] theorem fin56 : (56 : Fin 231).val = 56 := rfl
@[simp] theorem fin57 : (57 : Fin 231).val = 57 := rfl
@[simp] theorem fin58 : (58 : Fin 231).val = 58 := rfl
@[simp] theorem fin59 : (59 : Fin 231).val = 59 := rfl
@[simp] theorem fin60 : (60 : Fin 231).val = 60 := rfl
@[simp] theorem fin61 : (61 : Fin 231).val = 61 := rfl
@[simp] theorem fin62 : (62 : Fin 231).val = 62 := rfl
@[simp] theorem fin63 : (63 : Fin 231).val = 63 := rfl
@[simp] theorem fin64 : (64 : Fin 231).val = 64 := rfl
@[simp] theorem fin65 : (65 : Fin 231).val = 65 := rfl
@[simp] theorem fin66 : (66 : Fin 231).val = 66 := rfl
@[simp] theorem fin67 : (67 : Fin 231).val = 67 := rfl
@[simp] theorem fin68 : (68 : Fin 231).val = 68 := rfl
@[simp] theorem fin69 : (69 : Fin 231).val = 69 := rfl
@[simp] theorem fin70 : (70 : Fin 231).val = 70 := rfl
@[simp] theorem fin71 : (71 : Fin 231).val = 71 := rfl
@[simp] theorem fin72 : (72 : Fin 231).val = 72 := rfl
@[simp] theorem fin73 : (73 : Fin 231).val = 73 := rfl
@[simp] theorem fin74 : (74 : Fin 231).val = 74 := rfl
@[simp] theorem fin75 : (75 : Fin 231).val = 75 := rfl
@[simp] theorem fin76 : (76 : Fin 231).val = 76 := rfl
@[simp] theorem fin77 : (77 : Fin 231).val = 77 := rfl
@[simp] theorem fin78 : (78 : Fin 231).val = 78 := rfl
@[simp] theorem fin79 : (79 : Fin 231).val = 79 := rfl
@[simp] theorem fin80 : (80 : Fin 231).val = 80 := rfl
@[simp] theorem fin81 : (81 : Fin 231).val = 81 := rfl
@[simp] theorem fin82 : (82 : Fin 231).val = 82 := rfl
@[simp] theorem fin83 : (83 : Fin 231).val = 83 := rfl
@[simp] theorem fin84 : (84 : Fin 231).val = 84 := rfl
@[simp] theorem fin85 : (85 : Fin 231).val = 85 := rfl
@[simp] theorem fin86 : (86 : Fin 231).val = 86 := rfl
@[simp] theorem fin87 : (87 : Fin 231).val = 87 := rfl
@[simp] theorem fin88 : (88 : Fin 231).val = 88 := rfl
@[simp] theorem fin89 : (89 : Fin 231).val = 89 := rfl
@[simp] theorem fin90 : (90 : Fin 231).val = 90 := rfl
@[simp] theorem fin91 : (91 : Fin 231).val = 91 := rfl
@[simp] theorem fin92 : (92 : Fin 231).val = 92 := rfl
@[simp] theorem fin93 : (93 : Fin 231).val = 93 := rfl
@[simp] theorem fin94 : (94 : Fin 231).val = 94 := rfl
@[simp] theorem fin95 : (95 : Fin 231).val = 95 := rfl
@[simp] theorem fin96 : (96 : Fin 231).val = 96 := rfl
@[simp] theorem fin97 : (97 : Fin 231).val = 97 := rfl
@[simp] theorem fin98 : (98 : Fin 231).val = 98 := rfl
@[simp] theorem fin99 : (99 : Fin 231).val = 99 := rfl
@[simp] theorem fin100 : (100 : Fin 231).val = 100 := rfl
@[simp] theorem fin101 : (101 : Fin 231).val = 101 := rfl
@[simp] theorem fin102 : (102 : Fin 231).val = 102 := rfl
@[simp] theorem fin103 : (103 : Fin 231).val = 103 := rfl
@[simp] theorem fin104 : (104 : Fin 231).val = 104 := rfl
@[simp] theorem fin105 : (105 : Fin 231).val = 105 := rfl
@[simp] theorem fin106 : (106 : Fin 231).val = 106 := rfl
@[simp] theorem fin107 : (107 : Fin 231).val = 107 := rfl
@[simp] theorem fin108 : (108 : Fin 231).val = 108 := rfl
@[simp] theorem fin109 : (109 : Fin 231).val = 109 := rfl
@[simp] theorem fin110 : (110 : Fin 231).val = 110 := rfl
@[simp] theorem fin111 : (111 : Fin 231).val = 111 := rfl
@[simp] theorem fin112 : (112 : Fin 231).val = 112 := rfl
@[simp] theorem fin113 : (113 : Fin 231).val = 113 := rfl
@[simp] theorem fin114 : (114 : Fin 231).val = 114 := rfl
@[simp] theorem fin115 : (115 : Fin 231).val = 115 := rfl
@[simp] theorem fin116 : (116 : Fin 231).val = 116 := rfl
@[simp] theorem fin117 : (117 : Fin 231).val = 117 := rfl
@[simp] theorem fin118 : (118 : Fin 231).val = 118 := rfl
@[simp] theorem fin119 : (119 : Fin 231).val = 119 := rfl
@[simp] theorem fin120 : (120 : Fin 231).val = 120 := rfl
@[simp] theorem fin121 : (121 : Fin 231).val = 121 := rfl
@[simp] theorem fin122 : (122 : Fin 231).val = 122 := rfl
@[simp] theorem fin123 : (123 : Fin 231).val = 123 := rfl
@[simp] theorem fin124 : (124 : Fin 231).val = 124 := rfl
@[simp] theorem fin125 : (125 : Fin 231).val = 125 := rfl
@[simp] theorem fin126 : (126 : Fin 231).val = 126 := rfl
@[simp] theorem fin127 : (127 : Fin 231).val = 127 := rfl
@[simp] theorem fin128 : (128 : Fin 231).val = 128 := rfl
@[simp] theorem fin129 : (129 : Fin 231).val = 129 := rfl
@[simp] theorem fin130 : (130 : Fin 231).val = 130 := rfl
@[simp] theorem fin131 : (131 : Fin 231).val = 131 := rfl
@[simp] theorem fin132 : (132 : Fin 231).val = 132 := rfl
@[simp] theorem fin133 : (133 : Fin 231).val = 133 := rfl
@[simp] theorem fin134 : (134 : Fin 231).val = 134 := rfl
@[simp] theorem fin135 : (135 : Fin 231).val = 135 := rfl
@[simp] theorem fin136 : (136 : Fin 231).val = 136 := rfl
@[simp] theorem fin137 : (137 : Fin 231).val = 137 := rfl
@[simp] theorem fin138 : (138 : Fin 231).val = 138 := rfl
@[simp] theorem fin139 : (139 : Fin 231).val = 139 := rfl
@[simp] theorem fin140 : (140 : Fin 231).val = 140 := rfl
@[simp] theorem fin141 : (141 : Fin 231).val = 141 := rfl
@[simp] theorem fin142 : (142 : Fin 231).val = 142 := rfl
@[simp] theorem fin143 : (143 : Fin 231).val = 143 := rfl
@[simp] theorem fin144 : (144 : Fin 231).val = 144 := rfl
@[simp] theorem fin145 : (145 : Fin 231).val = 145 := rfl
@[simp] theorem fin146 : (146 : Fin 231).val = 146 := rfl
@[simp] theorem fin147 : (147 : Fin 231).val = 147 := rfl
@[simp] theorem fin148 : (148 : Fin 231).val = 148 := rfl
@[simp] theorem fin149 : (149 : Fin 231).val = 149 := rfl
@[simp] theorem fin150 : (150 : Fin 231).val = 150 := rfl
@[simp] theorem fin151 : (151 : Fin 231).val = 151 := rfl
@[simp] theorem fin152 : (152 : Fin 231).val = 152 := rfl
@[simp] theorem fin153 : (153 : Fin 231).val = 153 := rfl
@[simp] theorem fin154 : (154 : Fin 231).val = 154 := rfl
@[simp] theorem fin155 : (155 : Fin 231).val = 155 := rfl
@[simp] theorem fin156 : (156 : Fin 231).val = 156 := rfl
@[simp] theorem fin157 : (157 : Fin 231).val = 157 := rfl
@[simp] theorem fin158 : (158 : Fin 231).val = 158 := rfl
@[simp] theorem fin159 : (159 : Fin 231).val = 159 := rfl
@[simp] theorem fin160 : (160 : Fin 231).val = 160 := rfl
@[simp] theorem fin161 : (161 : Fin 231).val = 161 := rfl
@[simp] theorem fin162 : (162 : Fin 231).val = 162 := rfl
@[simp] theorem fin163 : (163 : Fin 231).val = 163 := rfl
@[simp] theorem fin164 : (164 : Fin 231).val = 164 := rfl
@[simp] theorem fin165 : (165 : Fin 231).val = 165 := rfl
@[simp] theorem fin166 : (166 : Fin 231).val = 166 := rfl
@[simp] theorem fin167 : (167 : Fin 231).val = 167 := rfl
@[simp] theorem fin168 : (168 : Fin 231).val = 168 := rfl
@[simp] theorem fin169 : (169 : Fin 231).val = 169 := rfl
@[simp] theorem fin170 : (170 : Fin 231).val = 170 := rfl
@[simp] theorem fin171 : (171 : Fin 231).val = 171 := rfl
@[simp] theorem fin172 : (172 : Fin 231).val = 172 := rfl
@[simp] theorem fin173 : (173 : Fin 231).val = 173 := rfl
@[simp] theorem fin174 : (174 : Fin 231).val = 174 := rfl
@[simp] theorem fin175 : (175 : Fin 231).val = 175 := rfl
@[simp] theorem fin176 : (176 : Fin 231).val = 176 := rfl
@[simp] theorem fin177 : (177 : Fin 231).val = 177 := rfl
@[simp] theorem fin178 : (178 : Fin 231).val = 178 := rfl
@[simp] theorem fin179 : (179 : Fin 231).val = 179 := rfl
@[simp] theorem fin180 : (180 : Fin 231).val = 180 := rfl
@[simp] theorem fin181 : (181 : Fin 231).val = 181 := rfl
@[simp] theorem fin182 : (182 : Fin 231).val = 182 := rfl
@[simp] theorem fin183 : (183 : Fin 231).val = 183 := rfl
@[simp] theorem fin184 : (184 : Fin 231).val = 184 := rfl
@[simp] theorem fin185 : (185 : Fin 231).val = 185 := rfl
@[simp] theorem fin186 : (186 : Fin 231).val = 186 := rfl
@[simp] theorem fin187 : (187 : Fin 231).val = 187 := rfl
@[simp] theorem fin188 : (188 : Fin 231).val = 188 := rfl
@[simp] theorem fin189 : (189 : Fin 231).val = 189 := rfl
@[simp] theorem fin190 : (190 : Fin 231).val = 190 := rfl
@[simp] theorem fin191 : (191 : Fin 231).val = 191 := rfl
@[simp] theorem fin192 : (192 : Fin 231).val = 192 := rfl
@[simp] theorem fin193 : (193 : Fin 231).val = 193 := rfl
@[simp] theorem fin194 : (194 : Fin 231).val = 194 := rfl
@[simp] theorem fin195 : (195 : Fin 231).val = 195 := rfl
@[simp] theorem fin196 : (196 : Fin 231).val = 196 := rfl
@[simp] theorem fin197 : (197 : Fin 231).val = 197 := rfl
@[simp] theorem fin198 : (198 : Fin 231).val = 198 := rfl
@[simp] theorem fin199 : (199 : Fin 231).val = 199 := rfl
@[simp] theorem fin200 : (200 : Fin 231).val = 200 := rfl
@[simp] theorem fin201 : (201 : Fin 231).val = 201 := rfl
@[simp] theorem fin202 : (202 : Fin 231).val = 202 := rfl
@[simp] theorem fin203 : (203 : Fin 231).val = 203 := rfl
@[simp] theorem fin204 : (204 : Fin 231).val = 204 := rfl
@[simp] theorem fin205 : (205 : Fin 231).val = 205 := rfl
@[simp] theorem fin206 : (206 : Fin 231).val = 206 := rfl
@[simp] theorem fin207 : (207 : Fin 231).val = 207 := rfl
@[simp] theorem fin208 : (208 : Fin 231).val = 208 := rfl
@[simp] theorem fin209 : (209 : Fin 231).val = 209 := rfl
@[simp] theorem fin210 : (210 : Fin 231).val = 210 := rfl
@[simp] theorem fin211 : (211 : Fin 231).val = 211 := rfl
@[simp] theorem fin212 : (212 : Fin 231).val = 212 := rfl
@[simp] theorem fin213 : (213 : Fin 231).val = 213 := rfl
@[simp] theorem fin214 : (214 : Fin 231).val = 214 := rfl
@[simp] theorem fin215 : (215 : Fin 231).val = 215 := rfl
@[simp] theorem fin216 : (216 : Fin 231).val = 216 := rfl
@[simp] theorem fin217 : (217 : Fin 231).val = 217 := rfl
@[simp] theorem fin218 : (218 : Fin 231).val = 218 := rfl
@[simp] theorem fin219 : (219 : Fin 231).val = 219 := rfl
@[simp] theorem fin220 : (220 : Fin 231).val = 220 := rfl
@[simp] theorem fin221 : (221 : Fin 231).val = 221 := rfl
@[simp] theorem fin222 : (222 : Fin 231).val = 222 := rfl
@[simp] theorem fin223 : (223 : Fin 231).val = 223 := rfl
@[simp] theorem fin224 : (224 : Fin 231).val = 224 := rfl
@[simp] theorem fin225 : (225 : Fin 231).val = 225 := rfl
@[simp] theorem fin226 : (226 : Fin 231).val = 226 := rfl
@[simp] theorem fin227 : (227 : Fin 231).val = 227 := rfl
@[simp] theorem fin228 : (228 : Fin 231).val = 228 := rfl
@[simp] theorem fin229 : (229 : Fin 231).val = 229 := rfl
@[simp] theorem fin230 : (230 : Fin 231).val = 230 := rfl

def again (s : Cpu) := s.setRipChecked (s.rip + BitVec.ofNat 64 5 + (-244))

def effectWith (back : Cpu → Cpu) (i : Fin 231) (s : Cpu) : Cpu :=
  match i.val with
  | 0 => (s.push .q s.regs.rbx).setRip (s.rip+1)
  | 1 => (s.push .q s.regs.rbp).setRip (s.rip+1)
  | 2 => (s.push .q s.regs.r12).setRip (s.rip+2)
  | 3 => (s.push .q s.regs.r13).setRip (s.rip+2)
  | 4 => (s.push .q s.regs.r14).setRip (s.rip+2)
  | 5 => (s.push .q s.regs.r15).setRip (s.rip+2)
  | 6 => ((s.setFlags (Flags.sub .q s.regs.rsp 104 s.flags)).setReg .q .rsp (s.regs.rsp-104)).setRip (s.rip+4)
  | 7 => (s.setReg .q .r15 s.regs.rdi).setRip (s.rip+3)
  | 8 => (s.setReg .q .r14 s.regs.rcx).setRip (s.rip+3)
  | 9 => load s .rbx (s.regs.rsi) 3
  | 10 => load s .rbp (s.regs.rsi+8) 4
  | 11 => ((s.setFlags (Flags.add .q s.regs.rbx s.regs.r15 s.flags)).setReg .q .rbx (s.regs.rbx+s.regs.r15)).setRip (s.rip+3)
  | 12 => ((s.setFlags (Flags.add .q s.regs.rbp s.regs.r15 s.flags)).setReg .q .rbp (s.regs.rbp+s.regs.r15)).setRip (s.rip+3)
  | 13 => load s .r12 (s.regs.rsi+16) 4
  | 14 => ((s.setFlags (Flags.add .q s.regs.r12 s.regs.rdx s.flags)).setReg .q .r12 (s.regs.r12+s.regs.rdx)).setRip (s.rip+3)
  | 15 => store s (s.regs.rsp+24) s.regs.r12 5
  | 16 => load s .r13 (s.regs.rsi+24) 4
  | 17 => ((s.setFlags (Flags.add .q s.regs.r13 s.regs.r12 s.flags)).setReg .q .r13 (s.regs.r13+s.regs.r12)).setRip (s.rip+3)
  | 18 => load s .rax (s.regs.rbp+24) 4
  | 19 => store s (s.regs.rsp) s.regs.rax 4
  | 20 => load s .rax (s.regs.rbp+16) 4
  | 21 => store s (s.regs.rsp+8) s.regs.rax 5
  | 22 => (s.undefBit.2.setFlags (Flags.logic .q ((s.mem.readSize .q (s.regs.rsp)) &&& 32) s.undefBit.1 s.flags)).setRip (s.rip+8)
  | 23 => if Cc.eval .e s.flags then s.setRipChecked (s.rip+6+134) else s.setRip (s.rip+6)
  | 24 => (s.setReg .q .rax s.regs.r13).setRip (s.rip+3)
  | 25 => ((s.setFlags (Flags.sub .q s.regs.rax s.regs.r12 s.flags)).setReg .q .rax (s.regs.rax-s.regs.r12)).setRip (s.rip+3)
  | 26 => (s.setFlags (Flags.sub .q s.regs.rax 12 s.flags)).setRip (s.rip+4)
  | 27 => if Cc.eval .b s.flags then s.setRipChecked (s.rip+6+863) else s.setRip (s.rip+6)
  | 28 => (s.setReg .q .rdi s.regs.r12).setRip (s.rip+3)
  | 29 => (s.setReg .d .rsi 1).setRip (s.rip+5)
  | 30 => (s.setReg .d .rdx 8).setRip (s.rip+5)
  | 31 => load s .rcx (s.regs.rsp+8) 5
  | 32 => zero s .r8 3
  | 33 => store s (s.regs.rsp+32) s.regs.rsi 5
  | 34 => store s (s.regs.rsp+40) s.regs.rdx 5
  | 35 => store s (s.regs.rsp+48) s.regs.rcx 5
  | 36 => store s (s.regs.rsp+56) s.regs.r8 5
  | 37 => store s (s.regs.rsp+80) s.regs.rdi 5
  | 38 => (s.setReg .q .rdi (s.regs.rsp+32)).setRip (s.rip+5)
  | 39 => (s.setReg .q .rsi (s.regs.rsp+40)).setRip (s.rip+5)
  | 40 => (s.setReg .q .rdx (s.regs.rsp+48)).setRip (s.rip+5)
  | 41 => (s.setReg .q .rcx (s.regs.rsp+56)).setRip (s.rip+5)
  | 42 => (s.setReg .q .r8 (s.regs.rsp+64)).setRip (s.rip+5)
  | 43 => callEffect (-415) s
  | 44 => load s .rax (s.regs.rsp+80) 5
  | 45 => load s .r10 (s.regs.rsp+64) 5
  | 46 => store s (s.regs.rax) s.regs.r10 3
  | 47 => (s.setReg .d .r10 (s.mem.readSize .d (s.regs.rsp+72))).setRip (s.rip+5)
  | 48 => ({s with mem := s.mem.writeSize .d (s.regs.rax+8) (Value.trunc .d s.regs.r10)} : Cpu).setRip (s.rip+4)
  | 49 => ((s.setFlags (Flags.add .q s.regs.rax 12 s.flags)).setReg .q .rax (s.regs.rax+12)).setRip (s.rip+4)
  | 50 => (s.setReg .q .r12 s.regs.rax).setRip (s.rip+3)
  | 51 => store (s.undefBit.2.setFlags (Flags.logic .q ((s.mem.readSize .q (s.regs.rsp)) ||| 256) s.undefBit.1 s.flags)) (s.regs.rsp) ((s.mem.readSize .q (s.regs.rsp)) ||| 256) 8
  | 52 => s.setRipChecked (s.rip+5+(745))
  | 53 => (s.undefBit.2.setFlags (Flags.logic .q ((s.mem.readSize .q (s.regs.rsp)) &&& 6) s.undefBit.1 s.flags)).setRip (s.rip+8)
  | 54 => if Cc.eval .e s.flags then s.setRipChecked (s.rip+6+167) else s.setRip (s.rip+6)
  | 55 => (s.setReg .q .rax s.regs.r13).setRip (s.rip+3)
  | 56 => ((s.setFlags (Flags.sub .q s.regs.rax s.regs.r12 s.flags)).setReg .q .rax (s.regs.rax-s.regs.r12)).setRip (s.rip+3)
  | 57 => (s.setFlags (Flags.sub .q s.regs.rax 12 s.flags)).setRip (s.rip+4)
  | 58 => if Cc.eval .b s.flags then s.setRipChecked (s.rip+6+715) else s.setRip (s.rip+6)
  | 59 => load s .rax (s.regs.rsp) 4
  | 60 => (s.setReg .q .rdx s.regs.rax).setRip (s.rip+3)
  | 61 => ((s.undefBit.2.setFlags (Flags.logic .q (s.regs.rdx &&& 2) s.undefBit.1 s.flags)).setReg .q .rdx (s.regs.rdx &&& 2)).setRip (s.rip+4)
  | 62 => (shift s .shr .rdx 1 (s.regs.rdx >>> (1 : Nat))).setRip (s.rip+3)
  | 63 => (s.setReg .d .rcx 2).setRip (s.rip+5)
  | 64 => (s.undefBit.2.setFlags (Flags.logic .q (s.regs.rax &&& 4) s.undefBit.1 s.flags)).setRip (s.rip+6)
  | 65 => if Cc.eval .ne s.flags then (s.setReg .q .rdx s.regs.rcx).setRip (s.rip+4) else s.setRip (s.rip+4)
  | 66 => (s.setReg .q .rdi s.regs.r12).setRip (s.rip+3)
  | 67 => (s.setReg .d .rsi 1).setRip (s.rip+5)
  | 68 => load s .rcx (s.regs.rsp+8) 5
  | 69 => zero s .r8 3
  | 70 => store s (s.regs.rsp+32) s.regs.rsi 5
  | 71 => store s (s.regs.rsp+40) s.regs.rdx 5
  | 72 => store s (s.regs.rsp+48) s.regs.rcx 5
  | 73 => store s (s.regs.rsp+56) s.regs.r8 5
  | 74 => store s (s.regs.rsp+80) s.regs.rdi 5
  | 75 => (s.setReg .q .rdi (s.regs.rsp+32)).setRip (s.rip+5)
  | 76 => (s.setReg .q .rsi (s.regs.rsp+40)).setRip (s.rip+5)
  | 77 => (s.setReg .q .rdx (s.regs.rsp+48)).setRip (s.rip+5)
  | 78 => (s.setReg .q .rcx (s.regs.rsp+56)).setRip (s.rip+5)
  | 79 => (s.setReg .q .r8 (s.regs.rsp+64)).setRip (s.rip+5)
  | 80 => callEffect (-587) s
  | 81 => load s .rax (s.regs.rsp+80) 5
  | 82 => load s .r10 (s.regs.rsp+64) 5
  | 83 => store s (s.regs.rax) s.regs.r10 3
  | 84 => (s.setReg .d .r10 (s.mem.readSize .d (s.regs.rsp+72))).setRip (s.rip+5)
  | 85 => ({s with mem := s.mem.writeSize .d (s.regs.rax+8) (Value.trunc .d s.regs.r10)} : Cpu).setRip (s.rip+4)
  | 86 => ((s.setFlags (Flags.add .q s.regs.rax 12 s.flags)).setReg .q .rax (s.regs.rax+12)).setRip (s.rip+4)
  | 87 => (s.setReg .q .r12 s.regs.rax).setRip (s.rip+3)
  | 88 => (s.undefBit.2.setFlags (Flags.logic .q ((s.mem.readSize .q (s.regs.rsp)) &&& 4) s.undefBit.1 s.flags)).setRip (s.rip+8)
  | 89 => if Cc.eval .e s.flags then s.setRipChecked (s.rip+2+7) else s.setRip (s.rip+2)
  | 90 => store (s.setFlags (Flags.dec .q (s.mem.readSize .q (s.regs.rbx+1536)) s.flags)) (s.regs.rbx+1536) ((s.mem.readSize .q (s.regs.rbx+1536))-1) 7
  | 91 => store (s.undefBit.2.setFlags (Flags.logic .q ((s.mem.readSize .q (s.regs.rsp)) &&& (-7)) s.undefBit.1 s.flags)) (s.regs.rsp) ((s.mem.readSize .q (s.regs.rsp)) &&& (-7)) 5
  | 92 => load s .r8 (s.regs.rbp+80) 4
  | 93 => (s.setFlags (Flags.sub .q s.regs.r8 65536 s.flags)).setRip (s.rip+7)
  | 94 => if Cc.eval .b s.flags then s.setRipChecked (s.rip+6+131) else s.setRip (s.rip+6)
  | 95 => (s.setReg .q .rax s.regs.r13).setRip (s.rip+3)
  | 96 => ((s.setFlags (Flags.sub .q s.regs.rax s.regs.r12 s.flags)).setReg .q .rax (s.regs.rax-s.regs.r12)).setRip (s.rip+3)
  | 97 => (s.setFlags (Flags.sub .q s.regs.rax 12 s.flags)).setRip (s.rip+4)
  | 98 => if Cc.eval .b s.flags then s.setRipChecked (s.rip+6+531) else s.setRip (s.rip+6)
  | 99 => (s.setReg .q .rdi s.regs.r12).setRip (s.rip+3)
  | 100 => (s.setReg .d .rsi 1).setRip (s.rip+5)
  | 101 => zero s .rdx 2
  | 102 => load s .rcx (s.regs.rsp+8) 5
  | 103 => store s (s.regs.rsp+32) s.regs.rsi 5
  | 104 => store s (s.regs.rsp+40) s.regs.rdx 5
  | 105 => store s (s.regs.rsp+48) s.regs.rcx 5
  | 106 => store s (s.regs.rsp+56) s.regs.r8 5
  | 107 => store s (s.regs.rsp+80) s.regs.rdi 5
  | 108 => (s.setReg .q .rdi (s.regs.rsp+32)).setRip (s.rip+5)
  | 109 => (s.setReg .q .rsi (s.regs.rsp+40)).setRip (s.rip+5)
  | 110 => (s.setReg .q .rdx (s.regs.rsp+48)).setRip (s.rip+5)
  | 111 => (s.setReg .q .rcx (s.regs.rsp+56)).setRip (s.rip+5)
  | 112 => (s.setReg .q .r8 (s.regs.rsp+64)).setRip (s.rip+5)
  | 113 => callEffect (-741) s
  | 114 => load s .rax (s.regs.rsp+80) 5
  | 115 => load s .r10 (s.regs.rsp+64) 5
  | 116 => store s (s.regs.rax) s.regs.r10 3
  | 117 => (s.setReg .d .r10 (s.mem.readSize .d (s.regs.rsp+72))).setRip (s.rip+5)
  | 118 => ({s with mem := s.mem.writeSize .d (s.regs.rax+8) (Value.trunc .d s.regs.r10)} : Cpu).setRip (s.rip+4)
  | 119 => ((s.setFlags (Flags.add .q s.regs.rax 12 s.flags)).setReg .q .rax (s.regs.rax+12)).setRip (s.rip+4)
  | 120 => (s.setReg .q .r12 s.regs.rax).setRip (s.rip+3)
  | 121 => load s .rax (s.regs.rbp+80) 4
  | 122 => store (s.setFlags (Flags.add .q (s.mem.readSize .q (s.regs.rbp+72)) s.regs.rax s.flags)) (s.regs.rbp+72) ((s.mem.readSize .q (s.regs.rbp+72)) + s.regs.rax) 4
  | 123 => store s (s.regs.rbp+80) 0 8
  | 124 => (s.setFlags (Flags.sub .q (s.mem.readSize .q (s.regs.rbp+88)) (-1) s.flags)).setRip (s.rip+5)
  | 125 => if Cc.eval .e s.flags then s.setRipChecked (s.rip+6+233) else s.setRip (s.rip+6)
  | 126 => load s .rax (s.regs.rbp+64) 4
  | 127 => (s.undefBit.2.setFlags (Flags.logic .q s.regs.rax s.undefBit.1 s.flags)).setRip (s.rip+3)
  | 128 => if Cc.eval .e s.flags then s.setRipChecked (s.rip+6+392) else s.setRip (s.rip+6)
  | 129 => (s.setReg .q .rcx s.regs.r13).setRip (s.rip+3)
  | 130 => ((s.setFlags (Flags.sub .q s.regs.rcx s.regs.r12 s.flags)).setReg .q .rcx (s.regs.rcx-s.regs.r12)).setRip (s.rip+3)
  | 131 => (s.setFlags (Flags.sub .q s.regs.rcx 13 s.flags)).setRip (s.rip+4)
  | 132 => if Cc.eval .b s.flags then s.setRipChecked (s.rip+6+376) else s.setRip (s.rip+6)
  | 133 => ((s.setFlags (Flags.sub .q s.regs.rcx 12 s.flags)).setReg .q .rcx (s.regs.rcx-12)).setRip (s.rip+4)
  | 134 => (s.setReg .q .rdx s.regs.rax).setRip (s.rip+3)
  | 135 => (s.setFlags (Flags.sub .q s.regs.rdx s.regs.rcx s.flags)).setRip (s.rip+3)
  | 136 => if Cc.eval .a s.flags then (s.setReg .q .rdx s.regs.rcx).setRip (s.rip+4) else s.setRip (s.rip+4)
  | 137 => (s.setReg .q .rdi s.regs.rbp).setRip (s.rip+3)
  | 138 => (s.setReg .q .rsi (s.regs.r12+12)).setRip (s.rip+5)
  | 139 => load s .rax (s.regs.rdi+88) 4
  | 140 => ((s.setFlags (Flags.sub .q s.regs.rdi s.regs.r15 s.flags)).setReg .q .rdi (s.regs.rdi-s.regs.r15)).setRip (s.rip+3)
  | 141 => store s (s.regs.rsp+32) s.regs.rax 5
  | 142 => store s (s.regs.rsp+40) s.regs.rdx 5
  | 143 => store s (s.regs.rsp+48) s.regs.rdi 5
  | 144 => (s.setReg .q .rdx s.regs.rsi).setRip (s.rip+3)
  | 145 => ((s.undefBit.2.setFlags (Flags.logic .q (s.regs.rsi &&& 7) s.undefBit.1 s.flags)).setReg .q .rsi (s.regs.rsi &&& 7)).setRip (s.rip+4)
  | 146 => store s (s.regs.rsp+56) s.regs.rsi 5
  | 147 => ((s.undefBit.2.setFlags (Flags.logic .q (s.regs.rdx &&& (-8)) s.undefBit.1 s.flags)).setReg .q .rdx (s.regs.rdx &&& (-8))).setRip (s.rip+4)
  | 148 => (s.setReg .q .rdi s.regs.r15).setRip (s.rip+3)
  | 149 => (s.setReg .q .rsi (s.regs.rsp+32)).setRip (s.rip+5)
  | 150 => callEffect (-803) s
  | 151 => load s .rax (s.regs.rsp+40) 5
  | 152 => store s (s.regs.rsp+16) s.regs.rax 5
  | 153 => (s.setReg .q .r8 s.regs.rax).setRip (s.rip+3)
  | 154 => (s.setReg .q .rdi s.regs.r12).setRip (s.rip+3)
  | 155 => (s.setReg .d .rsi 0).setRip (s.rip+5)
  | 156 => zero s .rdx 2
  | 157 => load s .rcx (s.regs.rsp+8) 5
  | 158 => store s (s.regs.rsp+32) s.regs.rsi 5
  | 159 => store s (s.regs.rsp+40) s.regs.rdx 5
  | 160 => store s (s.regs.rsp+48) s.regs.rcx 5
  | 161 => store s (s.regs.rsp+56) s.regs.r8 5
  | 162 => store s (s.regs.rsp+80) s.regs.rdi 5
  | 163 => (s.setReg .q .rdi (s.regs.rsp+32)).setRip (s.rip+5)
  | 164 => (s.setReg .q .rsi (s.regs.rsp+40)).setRip (s.rip+5)
  | 165 => (s.setReg .q .rdx (s.regs.rsp+48)).setRip (s.rip+5)
  | 166 => (s.setReg .q .rcx (s.regs.rsp+56)).setRip (s.rip+5)
  | 167 => (s.setReg .q .r8 (s.regs.rsp+64)).setRip (s.rip+5)
  | 168 => callEffect (-982) s
  | 169 => load s .rax (s.regs.rsp+80) 5
  | 170 => load s .r10 (s.regs.rsp+64) 5
  | 171 => store s (s.regs.rax) s.regs.r10 3
  | 172 => (s.setReg .d .r10 (s.mem.readSize .d (s.regs.rsp+72))).setRip (s.rip+5)
  | 173 => ({s with mem := s.mem.writeSize .d (s.regs.rax+8) (Value.trunc .d s.regs.r10)} : Cpu).setRip (s.rip+4)
  | 174 => ((s.setFlags (Flags.add .q s.regs.rax 12 s.flags)).setReg .q .rax (s.regs.rax+12)).setRip (s.rip+4)
  | 175 => ((s.setFlags (Flags.add .q s.regs.rax (s.mem.readSize .q (s.regs.rsp+16)) s.flags)).setReg .q .rax (s.regs.rax+(s.mem.readSize .q (s.regs.rsp+16)))).setRip (s.rip+5)
  | 176 => (s.setReg .q .r12 s.regs.rax).setRip (s.rip+3)
  | 177 => load s .rax (s.regs.rsp+16) 5
  | 178 => store (s.setFlags (Flags.sub .q (s.mem.readSize .q (s.regs.rbp+64)) s.regs.rax s.flags)) (s.regs.rbp+64) ((s.mem.readSize .q (s.regs.rbp+64))-s.regs.rax) 4
  | 179 => back s
  | 180 => load s .rax (s.regs.rsp) 4
  | 181 => (s.undefBit.2.setFlags (Flags.logic .q (s.regs.rax &&& 8) s.undefBit.1 s.flags)).setRip (s.rip+6)
  | 182 => if Cc.eval .e s.flags then s.setRipChecked (s.rip+6+134) else s.setRip (s.rip+6)
  | 183 => (s.undefBit.2.setFlags (Flags.logic .q (s.regs.rax &&& 16) s.undefBit.1 s.flags)).setRip (s.rip+6)
  | 184 => if Cc.eval .ne s.flags then s.setRipChecked (s.rip+2+126) else s.setRip (s.rip+2)
  | 185 => (s.setReg .q .rcx s.regs.r13).setRip (s.rip+3)
  | 186 => ((s.setFlags (Flags.sub .q s.regs.rcx s.regs.r12 s.flags)).setReg .q .rcx (s.regs.rcx-s.regs.r12)).setRip (s.rip+3)
  | 187 => (s.setFlags (Flags.sub .q s.regs.rcx 12 s.flags)).setRip (s.rip+4)
  | 188 => if Cc.eval .b s.flags then s.setRipChecked (s.rip+6+132) else s.setRip (s.rip+6)
  | 189 => (s.setReg .q .rdi s.regs.r12).setRip (s.rip+3)
  | 190 => (s.setReg .d .rsi 1).setRip (s.rip+5)
  | 191 => (s.setReg .d .rdx 4).setRip (s.rip+5)
  | 192 => load s .rcx (s.regs.rsp+8) 5
  | 193 => zero s .r8 3
  | 194 => store s (s.regs.rsp+32) s.regs.rsi 5
  | 195 => store s (s.regs.rsp+40) s.regs.rdx 5
  | 196 => store s (s.regs.rsp+48) s.regs.rcx 5
  | 197 => store s (s.regs.rsp+56) s.regs.r8 5
  | 198 => store s (s.regs.rsp+80) s.regs.rdi 5
  | 199 => (s.setReg .q .rdi (s.regs.rsp+32)).setRip (s.rip+5)
  | 200 => (s.setReg .q .rsi (s.regs.rsp+40)).setRip (s.rip+5)
  | 201 => (s.setReg .q .rdx (s.regs.rsp+48)).setRip (s.rip+5)
  | 202 => (s.setReg .q .rcx (s.regs.rsp+56)).setRip (s.rip+5)
  | 203 => (s.setReg .q .r8 (s.regs.rsp+64)).setRip (s.rip+5)
  | 204 => callEffect (-1146) s
  | 205 => load s .rax (s.regs.rsp+80) 5
  | 206 => load s .r10 (s.regs.rsp+64) 5
  | 207 => store s (s.regs.rax) s.regs.r10 3
  | 208 => (s.setReg .d .r10 (s.mem.readSize .d (s.regs.rsp+72))).setRip (s.rip+5)
  | 209 => ({s with mem := s.mem.writeSize .d (s.regs.rax+8) (Value.trunc .d s.regs.r10)} : Cpu).setRip (s.rip+4)
  | 210 => ((s.setFlags (Flags.add .q s.regs.rax 12 s.flags)).setReg .q .rax (s.regs.rax+12)).setRip (s.rip+4)
  | 211 => (s.setReg .q .r12 s.regs.rax).setRip (s.rip+3)
  | 212 => store (s.undefBit.2.setFlags (Flags.logic .q ((s.mem.readSize .q (s.regs.rsp)) ||| 16) s.undefBit.1 s.flags)) (s.regs.rsp) ((s.mem.readSize .q (s.regs.rsp)) ||| 16) 5
  | 213 => load s .rax (s.regs.rsp) 4
  | 214 => ((s.undefBit.2.setFlags (Flags.logic .q (s.regs.rax &&& 80) s.undefBit.1 s.flags)).setReg .q .rax (s.regs.rax &&& 80)).setRip (s.rip+4)
  | 215 => (s.setFlags (Flags.sub .q s.regs.rax 80 s.flags)).setRip (s.rip+4)
  | 216 => if Cc.eval .ne s.flags then s.setRipChecked (s.rip+2+8) else s.setRip (s.rip+2)
  | 217 => store (s.undefBit.2.setFlags (Flags.logic .q ((s.mem.readSize .q (s.regs.rsp)) ||| 256) s.undefBit.1 s.flags)) (s.regs.rsp) ((s.mem.readSize .q (s.regs.rsp)) ||| 256) 8
  | 218 => load s .rax (s.regs.rsp) 4
  | 219 => store s (s.regs.rbp+24) s.regs.rax 4
  | 220 => ((s.setFlags (Flags.sub .q s.regs.r12 (s.mem.readSize .q (s.regs.rsp+24)) s.flags)).setReg .q .r12 (s.regs.r12-(s.mem.readSize .q (s.regs.rsp+24)))).setRip (s.rip+5)
  | 221 => store s (s.regs.r14) s.regs.r12 3
  | 222 => zero s .rax 2
  | 223 => ((s.setFlags (Flags.add .q s.regs.rsp 104 s.flags)).setReg .q .rsp (s.regs.rsp+104)).setRip (s.rip+4)
  | 224 => ((s.setReg .q .rsp (s.regs.rsp+8)).setReg .q .r15 (s.mem.readSize .q s.regs.rsp)).setRip (s.rip+2)
  | 225 => ((s.setReg .q .rsp (s.regs.rsp+8)).setReg .q .r14 (s.mem.readSize .q s.regs.rsp)).setRip (s.rip+2)
  | 226 => ((s.setReg .q .rsp (s.regs.rsp+8)).setReg .q .r13 (s.mem.readSize .q s.regs.rsp)).setRip (s.rip+2)
  | 227 => ((s.setReg .q .rsp (s.regs.rsp+8)).setReg .q .r12 (s.mem.readSize .q s.regs.rsp)).setRip (s.rip+2)
  | 228 => ((s.setReg .q .rsp (s.regs.rsp+8)).setReg .q .rbp (s.mem.readSize .q s.regs.rsp)).setRip (s.rip+1)
  | 229 => ((s.setReg .q .rsp (s.regs.rsp+8)).setReg .q .rbx (s.mem.readSize .q s.regs.rsp)).setRip (s.rip+1)
  | _ => (s.setReg .q .rsp (s.regs.rsp+8)).setRip (s.mem.readSize .q s.regs.rsp)

abbrev effect := effectWith again

end Libp2p.YamuxEmit.X86_64
