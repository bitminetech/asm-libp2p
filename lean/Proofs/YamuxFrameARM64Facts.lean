import Proofs.YamuxFrameARM64Begin

namespace Libp2p.YamuxFrame.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

variable {c : Call} {s t u : State} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false

@[simp] theorem accessAt0 (s : State) : accesses s instructions[0] = [.write (s.sp+(-256)) 8,.write (s.sp+(-256)+8) 8] := rfl
@[simp] theorem allowAt0 (s : State) : allowed s 0 = (s.spAligned = true ∧ s.mem.canWrite (address (s.sp - 256) 0) 8 = true ∧ s.mem.canWrite (address (s.sp - 256) 8) 8 = true) := rfl
@[simp] theorem accessAt1 (s : State) : accesses s instructions[1] = [] := rfl
@[simp] theorem allowAt1 (s : State) : allowed s 1 = (s.spAligned = true) := rfl
@[simp] theorem accessAt2 (s : State) : accesses s instructions[2] = [.write (s.sp+16) 8] := rfl
@[simp] theorem allowAt2 (s : State) : allowed s 2 = (s.spAligned = true ∧ s.mem.canWrite (address s.sp 16) 8 = true) := rfl
@[simp] theorem accessAt3 (s : State) : accesses s instructions[3] = [.write (s.sp+24) 8] := rfl
@[simp] theorem allowAt3 (s : State) : allowed s 3 = (s.spAligned = true ∧ s.mem.canWrite (address s.sp 24) 8 = true) := rfl
@[simp] theorem accessAt4 (s : State) : accesses s instructions[4] = [.write (s.sp+32) 8] := rfl
@[simp] theorem allowAt4 (s : State) : allowed s 4 = (s.spAligned = true ∧ s.mem.canWrite (address s.sp 32) 8 = true) := rfl
@[simp] theorem accessAt5 (s : State) : accesses s instructions[5] = [.write (s.sp+56) 8] := rfl
@[simp] theorem allowAt5 (s : State) : allowed s 5 = (s.spAligned = true ∧ s.mem.canWrite (address s.sp 56) 8 = true) := rfl
@[simp] theorem accessAt6 (s : State) : accesses s instructions[6] = [.read (s.readReg64 .x1+0) 8] := rfl
@[simp] theorem allowAt6 (s : State) : allowed s 6 = (s.mem.canRead (address (r64 s .x1) 0) 8 = true) := rfl
@[simp] theorem accessAt7 (s : State) : accesses s instructions[7] = [.write (s.sp+48) 8] := rfl
@[simp] theorem allowAt7 (s : State) : allowed s 7 = (s.spAligned = true ∧ s.mem.canWrite (address s.sp 48) 8 = true) := rfl
@[simp] theorem accessAt8 (s : State) : accesses s instructions[8] = [] := rfl
@[simp] theorem allowAt8 (s : State) : allowed s 8 = (True) := rfl
@[simp] theorem accessAt9 (s : State) : accesses s instructions[9] = [.read (s.readReg64 .x4+1432) 8] := rfl
@[simp] theorem allowAt9 (s : State) : allowed s 9 = (s.mem.canRead (address (r64 s .x4) 1432) 8 = true) := rfl
@[simp] theorem accessAt10 (s : State) : accesses s instructions[10] = [] := rfl
@[simp] theorem allowAt10 (s : State) : allowed s 10 = (True) := rfl
@[simp] theorem accessAt11 (s : State) : accesses s instructions[11] = [] := rfl
@[simp] theorem allowAt11 (s : State) : allowed s 11 = (True) := rfl
@[simp] theorem accessAt12 (s : State) : accesses s instructions[12] = [] := rfl
@[simp] theorem allowAt12 (s : State) : allowed s 12 = (True) := rfl
@[simp] theorem accessAt13 (s : State) : accesses s instructions[13] = [] := rfl
@[simp] theorem allowAt13 (s : State) : allowed s 13 = (True) := rfl
@[simp] theorem accessAt14 (s : State) : accesses s instructions[14] = [] := rfl
@[simp] theorem allowAt14 (s : State) : allowed s 14 = (True) := rfl
@[simp] theorem accessAt15 (s : State) : accesses s instructions[15] = [] := rfl
@[simp] theorem allowAt15 (s : State) : allowed s 15 = (True) := rfl
@[simp] theorem accessAt16 (s : State) : accesses s instructions[16] = [] := rfl
@[simp] theorem allowAt16 (s : State) : allowed s 16 = (True) := rfl
@[simp] theorem accessAt17 (s : State) : accesses s instructions[17] = [.write (s.sp+104) 8] := rfl
@[simp] theorem allowAt17 (s : State) : allowed s 17 = (s.spAligned = true ∧ s.mem.canWrite (address s.sp 104) 8 = true) := rfl
@[simp] theorem accessAt18 (s : State) : accesses s instructions[18] = [] := rfl
@[simp] theorem allowAt18 (s : State) : allowed s 18 = (True) := rfl
@[simp] theorem accessAt19 (s : State) : accesses s instructions[19] = [] := rfl
@[simp] theorem allowAt19 (s : State) : allowed s 19 = (True) := rfl
@[simp] theorem accessAt20 (s : State) : accesses s instructions[20] = [] := rfl
@[simp] theorem allowAt20 (s : State) : allowed s 20 = (True) := rfl
@[simp] theorem accessAt21 (s : State) : accesses s instructions[21] = [] := rfl
@[simp] theorem allowAt21 (s : State) : allowed s 21 = (True) := rfl
@[simp] theorem accessAt22 (s : State) : accesses s instructions[22] = [] := rfl
@[simp] theorem allowAt22 (s : State) : allowed s 22 = (True) := rfl
@[simp] theorem accessAt23 (s : State) : accesses s instructions[23] = [] := rfl
@[simp] theorem allowAt23 (s : State) : allowed s 23 = (True) := rfl
@[simp] theorem accessAt24 (s : State) : accesses s instructions[24] = [] := rfl
@[simp] theorem allowAt24 (s : State) : allowed s 24 = (True) := rfl
@[simp] theorem accessAt25 (s : State) : accesses s instructions[25] = [] := rfl
@[simp] theorem allowAt25 (s : State) : allowed s 25 = (True) := rfl
@[simp] theorem accessAt26 (s : State) : accesses s instructions[26] = [.write (s.sp+112) 8] := rfl
@[simp] theorem allowAt26 (s : State) : allowed s 26 = (s.spAligned = true ∧ s.mem.canWrite (address s.sp 112) 8 = true) := rfl
@[simp] theorem accessAt27 (s : State) : accesses s instructions[27] = [] := rfl
@[simp] theorem allowAt27 (s : State) : allowed s 27 = (True) := rfl
@[simp] theorem accessAt28 (s : State) : accesses s instructions[28] = [] := rfl
@[simp] theorem allowAt28 (s : State) : allowed s 28 = (True) := rfl
@[simp] theorem accessAt29 (s : State) : accesses s instructions[29] = [] := rfl
@[simp] theorem allowAt29 (s : State) : allowed s 29 = (True) := rfl
@[simp] theorem accessAt30 (s : State) : accesses s instructions[30] = [] := rfl
@[simp] theorem allowAt30 (s : State) : allowed s 30 = (True) := rfl
@[simp] theorem accessAt31 (s : State) : accesses s instructions[31] = [] := rfl
@[simp] theorem allowAt31 (s : State) : allowed s 31 = (True) := rfl
@[simp] theorem accessAt32 (s : State) : accesses s instructions[32] = [] := rfl
@[simp] theorem allowAt32 (s : State) : allowed s 32 = (True) := rfl
@[simp] theorem accessAt33 (s : State) : accesses s instructions[33] = [] := rfl
@[simp] theorem allowAt33 (s : State) : allowed s 33 = (True) := rfl
@[simp] theorem accessAt34 (s : State) : accesses s instructions[34] = [] := rfl
@[simp] theorem allowAt34 (s : State) : allowed s 34 = (True) := rfl
@[simp] theorem accessAt35 (s : State) : accesses s instructions[35] = [] := rfl
@[simp] theorem allowAt35 (s : State) : allowed s 35 = (True) := rfl
@[simp] theorem accessAt36 (s : State) : accesses s instructions[36] = [] := rfl
@[simp] theorem allowAt36 (s : State) : allowed s 36 = (True) := rfl
@[simp] theorem accessAt37 (s : State) : accesses s instructions[37] = [] := rfl
@[simp] theorem allowAt37 (s : State) : allowed s 37 = (True) := rfl
@[simp] theorem accessAt38 (s : State) : accesses s instructions[38] = [] := rfl
@[simp] theorem allowAt38 (s : State) : allowed s 38 = (True) := rfl
@[simp] theorem accessAt39 (s : State) : accesses s instructions[39] = [] := rfl
@[simp] theorem allowAt39 (s : State) : allowed s 39 = (True) := rfl
@[simp] theorem accessAt40 (s : State) : accesses s instructions[40] = [] := rfl
@[simp] theorem allowAt40 (s : State) : allowed s 40 = (True) := rfl
@[simp] theorem accessAt41 (s : State) : accesses s instructions[41] = [] := rfl
@[simp] theorem allowAt41 (s : State) : allowed s 41 = (True) := rfl
@[simp] theorem accessAt42 (s : State) : accesses s instructions[42] = [] := rfl
@[simp] theorem allowAt42 (s : State) : allowed s 42 = (True) := rfl
@[simp] theorem accessAt43 (s : State) : accesses s instructions[43] = [] := rfl
@[simp] theorem allowAt43 (s : State) : allowed s 43 = (True) := rfl
@[simp] theorem accessAt44 (s : State) : accesses s instructions[44] = [.write (s.sp+72) 8] := rfl
@[simp] theorem allowAt44 (s : State) : allowed s 44 = (s.spAligned = true ∧ s.mem.canWrite (address s.sp 72) 8 = true) := rfl
@[simp] theorem accessAt45 (s : State) : accesses s instructions[45] = [.read (s.readReg64 .x4+1440) 8] := rfl
@[simp] theorem allowAt45 (s : State) : allowed s 45 = (s.mem.canRead (address (r64 s .x4) 1440) 8 = true) := rfl
@[simp] theorem accessAt46 (s : State) : accesses s instructions[46] = [] := rfl
@[simp] theorem allowAt46 (s : State) : allowed s 46 = (True) := rfl
@[simp] theorem accessAt47 (s : State) : accesses s instructions[47] = [] := rfl
@[simp] theorem allowAt47 (s : State) : allowed s 47 = (True) := rfl
@[simp] theorem accessAt48 (s : State) : accesses s instructions[48] = [] := rfl
@[simp] theorem allowAt48 (s : State) : allowed s 48 = (True) := rfl
@[simp] theorem accessAt49 (s : State) : accesses s instructions[49] = [] := rfl
@[simp] theorem allowAt49 (s : State) : allowed s 49 = (True) := rfl
@[simp] theorem accessAt50 (s : State) : accesses s instructions[50] = [] := rfl
@[simp] theorem allowAt50 (s : State) : allowed s 50 = (True) := rfl
@[simp] theorem accessAt51 (s : State) : accesses s instructions[51] = [] := rfl
@[simp] theorem allowAt51 (s : State) : allowed s 51 = (True) := rfl
@[simp] theorem accessAt52 (s : State) : accesses s instructions[52] = [] := rfl
@[simp] theorem allowAt52 (s : State) : allowed s 52 = (True) := rfl
@[simp] theorem accessAt53 (s : State) : accesses s instructions[53] = [] := rfl
@[simp] theorem allowAt53 (s : State) : allowed s 53 = (True) := rfl
@[simp] theorem accessAt54 (s : State) : accesses s instructions[54] = [] := rfl
@[simp] theorem allowAt54 (s : State) : allowed s 54 = (True) := rfl
@[simp] theorem accessAt55 (s : State) : accesses s instructions[55] = [] := rfl
@[simp] theorem allowAt55 (s : State) : allowed s 55 = (True) := rfl
@[simp] theorem accessAt56 (s : State) : accesses s instructions[56] = [] := rfl
@[simp] theorem allowAt56 (s : State) : allowed s 56 = (True) := rfl
@[simp] theorem accessAt57 (s : State) : accesses s instructions[57] = [] := rfl
@[simp] theorem allowAt57 (s : State) : allowed s 57 = (True) := rfl
@[simp] theorem accessAt58 (s : State) : accesses s instructions[58] = [] := rfl
@[simp] theorem allowAt58 (s : State) : allowed s 58 = (True) := rfl
@[simp] theorem accessAt59 (s : State) : accesses s instructions[59] = [] := rfl
@[simp] theorem allowAt59 (s : State) : allowed s 59 = (True) := rfl
@[simp] theorem accessAt60 (s : State) : accesses s instructions[60] = [] := rfl
@[simp] theorem allowAt60 (s : State) : allowed s 60 = (True) := rfl
@[simp] theorem accessAt61 (s : State) : accesses s instructions[61] = [] := rfl
@[simp] theorem allowAt61 (s : State) : allowed s 61 = (True) := rfl
@[simp] theorem accessAt62 (s : State) : accesses s instructions[62] = [] := rfl
@[simp] theorem allowAt62 (s : State) : allowed s 62 = (True) := rfl
@[simp] theorem accessAt63 (s : State) : accesses s instructions[63] = [.write (s.sp+40) 8] := rfl
@[simp] theorem allowAt63 (s : State) : allowed s 63 = (s.spAligned = true ∧ s.mem.canWrite (address s.sp 40) 8 = true) := rfl
@[simp] theorem accessAt64 (s : State) : accesses s instructions[64] = [.read (s.sp+104) 8] := rfl
@[simp] theorem allowAt64 (s : State) : allowed s 64 = (s.spAligned = true ∧ s.mem.canRead (address s.sp 104) 8 = true) := rfl
@[simp] theorem accessAt65 (s : State) : accesses s instructions[65] = [] := rfl
@[simp] theorem allowAt65 (s : State) : allowed s 65 = (True) := rfl
@[simp] theorem accessAt66 (s : State) : accesses s instructions[66] = [] := rfl
@[simp] theorem allowAt66 (s : State) : allowed s 66 = (True) := rfl
@[simp] theorem accessAt67 (s : State) : accesses s instructions[67] = [] := rfl
@[simp] theorem allowAt67 (s : State) : allowed s 67 = (True) := rfl
@[simp] theorem accessAt68 (s : State) : accesses s instructions[68] = [] := rfl
@[simp] theorem allowAt68 (s : State) : allowed s 68 = (True) := rfl
@[simp] theorem accessAt69 (s : State) : accesses s instructions[69] = [.read (s.sp+72) 8] := rfl
@[simp] theorem allowAt69 (s : State) : allowed s 69 = (s.spAligned = true ∧ s.mem.canRead (address s.sp 72) 8 = true) := rfl
@[simp] theorem accessAt70 (s : State) : accesses s instructions[70] = [] := rfl
@[simp] theorem allowAt70 (s : State) : allowed s 70 = (True) := rfl
@[simp] theorem accessAt71 (s : State) : accesses s instructions[71] = [] := rfl
@[simp] theorem allowAt71 (s : State) : allowed s 71 = (True) := rfl
@[simp] theorem accessAt72 (s : State) : accesses s instructions[72] = [.read (s.sp+48) 8] := rfl
@[simp] theorem allowAt72 (s : State) : allowed s 72 = (s.spAligned = true ∧ s.mem.canRead (address s.sp 48) 8 = true) := rfl
@[simp] theorem accessAt73 (s : State) : accesses s instructions[73] = [.write (s.sp+64) 8] := rfl
@[simp] theorem allowAt73 (s : State) : allowed s 73 = (s.spAligned = true ∧ s.mem.canWrite (address s.sp 64) 8 = true) := rfl
@[simp] theorem accessAt74 (s : State) : accesses s instructions[74] = [.read (s.sp+112) 8] := rfl
@[simp] theorem allowAt74 (s : State) : allowed s 74 = (s.spAligned = true ∧ s.mem.canRead (address s.sp 112) 8 = true) := rfl
@[simp] theorem accessAt75 (s : State) : accesses s instructions[75] = [] := rfl
@[simp] theorem allowAt75 (s : State) : allowed s 75 = (True) := rfl
@[simp] theorem accessAt76 (s : State) : accesses s instructions[76] = [] := rfl
@[simp] theorem allowAt76 (s : State) : allowed s 76 = (True) := rfl
@[simp] theorem accessAt77 (s : State) : accesses s instructions[77] = [] := rfl
@[simp] theorem allowAt77 (s : State) : allowed s 77 = (True) := rfl
@[simp] theorem accessAt78 (s : State) : accesses s instructions[78] = [.write (s.sp+80) 8] := rfl
@[simp] theorem allowAt78 (s : State) : allowed s 78 = (s.spAligned = true ∧ s.mem.canWrite (address s.sp 80) 8 = true) := rfl
@[simp] theorem accessAt79 (s : State) : accesses s instructions[79] = [] := rfl
@[simp] theorem allowAt79 (s : State) : allowed s 79 = (s.spAligned = true) := rfl
@[simp] theorem accessAt80 (s : State) : accesses s instructions[80] = [] := rfl
@[simp] theorem allowAt80 (s : State) : allowed s 80 = (s.spAligned = true) := rfl
@[simp] theorem accessAt81 (s : State) : accesses s instructions[81] = [] := rfl
@[simp] theorem allowAt81 (s : State) : allowed s 81 = (True) := rfl
@[simp] theorem accessAt82 (s : State) : accesses s instructions[82] = [.read (s.sp+88) 8] := rfl
@[simp] theorem allowAt82 (s : State) : allowed s 82 = (s.spAligned = true ∧ s.mem.canRead (address s.sp 88) 8 = true) := rfl
@[simp] theorem accessAt83 (s : State) : accesses s instructions[83] = [] := rfl
@[simp] theorem allowAt83 (s : State) : allowed s 83 = (True) := rfl
@[simp] theorem accessAt84 (s : State) : accesses s instructions[84] = [] := rfl
@[simp] theorem allowAt84 (s : State) : allowed s 84 = (True) := rfl
@[simp] theorem accessAt85 (s : State) : accesses s instructions[85] = [.read (s.sp+16) 8] := rfl
@[simp] theorem allowAt85 (s : State) : allowed s 85 = (s.spAligned = true ∧ s.mem.canRead (address s.sp 16) 8 = true) := rfl
@[simp] theorem accessAt86 (s : State) : accesses s instructions[86] = [.read (s.sp+48) 8] := rfl
@[simp] theorem allowAt86 (s : State) : allowed s 86 = (s.spAligned = true ∧ s.mem.canRead (address s.sp 48) 8 = true) := rfl
@[simp] theorem accessAt87 (s : State) : accesses s instructions[87] = [] := rfl
@[simp] theorem allowAt87 (s : State) : allowed s 87 = (True) := rfl
@[simp] theorem accessAt88 (s : State) : accesses s instructions[88] = [.read (s.sp+112) 8] := rfl
@[simp] theorem allowAt88 (s : State) : allowed s 88 = (s.spAligned = true ∧ s.mem.canRead (address s.sp 112) 8 = true) := rfl
@[simp] theorem accessAt89 (s : State) : accesses s instructions[89] = [.write (s.readReg64 .x4+1480) 8] := rfl
@[simp] theorem allowAt89 (s : State) : allowed s 89 = (s.mem.canWrite (address (r64 s .x4) 1480) 8 = true) := rfl
@[simp] theorem accessAt90 (s : State) : accesses s instructions[90] = [] := rfl
@[simp] theorem allowAt90 (s : State) : allowed s 90 = (True) := rfl
@[simp] theorem accessAt91 (s : State) : accesses s instructions[91] = [] := rfl
@[simp] theorem allowAt91 (s : State) : allowed s 91 = (True) := rfl
@[simp] theorem accessAt92 (s : State) : accesses s instructions[92] = [] := rfl
@[simp] theorem allowAt92 (s : State) : allowed s 92 = (s.spAligned = true) := rfl
@[simp] theorem accessAt93 (s : State) : accesses s instructions[93] = [] := rfl
@[simp] theorem allowAt93 (s : State) : allowed s 93 = (s.spAligned = true) := rfl
@[simp] theorem accessAt94 (s : State) : accesses s instructions[94] = [] := rfl
@[simp] theorem allowAt94 (s : State) : allowed s 94 = (True) := rfl
@[simp] theorem accessAt95 (s : State) : accesses s instructions[95] = [.read (s.sp+16) 8] := rfl
@[simp] theorem allowAt95 (s : State) : allowed s 95 = (s.spAligned = true ∧ s.mem.canRead (address s.sp 16) 8 = true) := rfl
@[simp] theorem accessAt96 (s : State) : accesses s instructions[96] = [.read (s.sp+48) 8] := rfl
@[simp] theorem allowAt96 (s : State) : allowed s 96 = (s.spAligned = true ∧ s.mem.canRead (address s.sp 48) 8 = true) := rfl
@[simp] theorem accessAt97 (s : State) : accesses s instructions[97] = [] := rfl
@[simp] theorem allowAt97 (s : State) : allowed s 97 = (True) := rfl
@[simp] theorem accessAt98 (s : State) : accesses s instructions[98] = [.read (s.sp+96) 8] := rfl
@[simp] theorem allowAt98 (s : State) : allowed s 98 = (s.spAligned = true ∧ s.mem.canRead (address s.sp 96) 8 = true) := rfl
@[simp] theorem accessAt99 (s : State) : accesses s instructions[99] = [.write (s.readReg64 .x4+1464) 8] := rfl
@[simp] theorem allowAt99 (s : State) : allowed s 99 = (s.mem.canWrite (address (r64 s .x4) 1464) 8 = true) := rfl
@[simp] theorem accessAt100 (s : State) : accesses s instructions[100] = [.read (s.sp+88) 8] := rfl
@[simp] theorem allowAt100 (s : State) : allowed s 100 = (s.spAligned = true ∧ s.mem.canRead (address s.sp 88) 8 = true) := rfl
@[simp] theorem accessAt101 (s : State) : accesses s instructions[101] = [] := rfl
@[simp] theorem allowAt101 (s : State) : allowed s 101 = (True) := rfl
@[simp] theorem accessAt102 (s : State) : accesses s instructions[102] = [.read (s.sp+40) 8] := rfl
@[simp] theorem allowAt102 (s : State) : allowed s 102 = (s.spAligned = true ∧ s.mem.canRead (address s.sp 40) 8 = true) := rfl
@[simp] theorem accessAt103 (s : State) : accesses s instructions[103] = [.read (s.sp+104) 8] := rfl
@[simp] theorem allowAt103 (s : State) : allowed s 103 = (s.spAligned = true ∧ s.mem.canRead (address s.sp 104) 8 = true) := rfl
@[simp] theorem accessAt104 (s : State) : accesses s instructions[104] = [] := rfl
@[simp] theorem allowAt104 (s : State) : allowed s 104 = (True) := rfl
@[simp] theorem accessAt105 (s : State) : accesses s instructions[105] = [] := rfl
@[simp] theorem allowAt105 (s : State) : allowed s 105 = (True) := rfl
@[simp] theorem accessAt106 (s : State) : accesses s instructions[106] = [.read (s.readReg64 .x5+72) 8] := rfl
@[simp] theorem allowAt106 (s : State) : allowed s 106 = (s.mem.canRead (address (r64 s .x5) 72) 8 = true) := rfl
@[simp] theorem accessAt107 (s : State) : accesses s instructions[107] = [] := rfl
@[simp] theorem allowAt107 (s : State) : allowed s 107 = (True) := rfl
@[simp] theorem accessAt108 (s : State) : accesses s instructions[108] = [] := rfl
@[simp] theorem allowAt108 (s : State) : allowed s 108 = (True) := rfl
@[simp] theorem accessAt109 (s : State) : accesses s instructions[109] = [] := rfl
@[simp] theorem allowAt109 (s : State) : allowed s 109 = (True) := rfl
@[simp] theorem accessAt110 (s : State) : accesses s instructions[110] = [.write (s.readReg64 .x4+1472) 8] := rfl
@[simp] theorem allowAt110 (s : State) : allowed s 110 = (s.mem.canWrite (address (r64 s .x4) 1472) 8 = true) := rfl
@[simp] theorem accessAt111 (s : State) : accesses s instructions[111] = [] := rfl
@[simp] theorem allowAt111 (s : State) : allowed s 111 = (True) := rfl
@[simp] theorem accessAt112 (s : State) : accesses s instructions[112] = [] := rfl
@[simp] theorem allowAt112 (s : State) : allowed s 112 = (True) := rfl
@[simp] theorem accessAt113 (s : State) : accesses s instructions[113] = [] := rfl
@[simp] theorem allowAt113 (s : State) : allowed s 113 = (True) := rfl
@[simp] theorem accessAt114 (s : State) : accesses s instructions[114] = [.read (s.readReg64 .x5+64) 8] := rfl
@[simp] theorem allowAt114 (s : State) : allowed s 114 = (s.mem.canRead (address (r64 s .x5) 64) 8 = true) := rfl
@[simp] theorem accessAt115 (s : State) : accesses s instructions[115] = [] := rfl
@[simp] theorem allowAt115 (s : State) : allowed s 115 = (True) := rfl
@[simp] theorem accessAt116 (s : State) : accesses s instructions[116] = [.write (s.readReg64 .x5+64) 8] := rfl
@[simp] theorem allowAt116 (s : State) : allowed s 116 = (s.mem.canWrite (address (r64 s .x5) 64) 8 = true) := rfl
@[simp] theorem accessAt117 (s : State) : accesses s instructions[117] = [.read (s.sp+88) 8] := rfl
@[simp] theorem allowAt117 (s : State) : allowed s 117 = (s.spAligned = true ∧ s.mem.canRead (address s.sp 88) 8 = true) := rfl
@[simp] theorem accessAt118 (s : State) : accesses s instructions[118] = [.write (s.sp+64) 8] := rfl
@[simp] theorem allowAt118 (s : State) : allowed s 118 = (s.spAligned = true ∧ s.mem.canWrite (address s.sp 64) 8 = true) := rfl
@[simp] theorem accessAt119 (s : State) : accesses s instructions[119] = [] := rfl
@[simp] theorem allowAt119 (s : State) : allowed s 119 = (True) := rfl
@[simp] theorem accessAt120 (s : State) : accesses s instructions[120] = [.read (s.sp+48) 8] := rfl
@[simp] theorem allowAt120 (s : State) : allowed s 120 = (s.spAligned = true ∧ s.mem.canRead (address s.sp 48) 8 = true) := rfl
@[simp] theorem accessAt121 (s : State) : accesses s instructions[121] = [.write (s.sp+240) 8] := rfl
@[simp] theorem allowAt121 (s : State) : allowed s 121 = (s.spAligned = true ∧ s.mem.canWrite (address s.sp 240) 8 = true) := rfl
@[simp] theorem accessAt122 (s : State) : accesses s instructions[122] = [] := rfl
@[simp] theorem allowAt122 (s : State) : allowed s 122 = (True) := rfl
@[simp] theorem accessAt123 (s : State) : accesses s instructions[123] = [.write (s.sp+248) 8] := rfl
@[simp] theorem allowAt123 (s : State) : allowed s 123 = (s.spAligned = true ∧ s.mem.canWrite (address s.sp 248) 8 = true) := rfl
@[simp] theorem accessAt124 (s : State) : accesses s instructions[124] = [.read (s.readReg64 .x5+0) 8] := rfl
@[simp] theorem allowAt124 (s : State) : allowed s 124 = (s.mem.canRead (address (r64 s .x5) 0) 8 = true) := rfl
@[simp] theorem accessAt125 (s : State) : accesses s instructions[125] = [] := rfl
@[simp] theorem allowAt125 (s : State) : allowed s 125 = (True) := rfl
@[simp] theorem accessAt126 (s : State) : accesses s instructions[126] = [] := rfl
@[simp] theorem allowAt126 (s : State) : allowed s 126 = (True) := rfl
@[simp] theorem accessAt127 (s : State) : accesses s instructions[127] = [.write (s.sp+224) 8] := rfl
@[simp] theorem allowAt127 (s : State) : allowed s 127 = (s.spAligned = true ∧ s.mem.canWrite (address s.sp 224) 8 = true) := rfl
@[simp] theorem accessAt128 (s : State) : accesses s instructions[128] = [] := rfl
@[simp] theorem allowAt128 (s : State) : allowed s 128 = (True) := rfl
@[simp] theorem accessAt129 (s : State) : accesses s instructions[129] = [.write (s.sp+232) 8] := rfl
@[simp] theorem allowAt129 (s : State) : allowed s 129 = (s.spAligned = true ∧ s.mem.canWrite (address s.sp 232) 8 = true) := rfl
@[simp] theorem accessAt130 (s : State) : accesses s instructions[130] = [.read (s.readReg64 .x4+1480) 8] := rfl
@[simp] theorem allowAt130 (s : State) : allowed s 130 = (s.mem.canRead (address (r64 s .x4) 1480) 8 = true) := rfl
@[simp] theorem accessAt131 (s : State) : accesses s instructions[131] = [] := rfl
@[simp] theorem allowAt131 (s : State) : allowed s 131 = (True) := rfl
@[simp] theorem accessAt132 (s : State) : accesses s instructions[132] = [] := rfl
@[simp] theorem allowAt132 (s : State) : allowed s 132 = (True) := rfl
@[simp] theorem accessAt133 (s : State) : accesses s instructions[133] = [] := rfl
@[simp] theorem allowAt133 (s : State) : allowed s 133 = (True) := rfl
@[simp] theorem accessAt134 (s : State) : accesses s instructions[134] = [.write (s.sp+88) 8] := rfl
@[simp] theorem allowAt134 (s : State) : allowed s 134 = (s.spAligned = true ∧ s.mem.canWrite (address s.sp 88) 8 = true) := rfl
@[simp] theorem accessAt135 (s : State) : accesses s instructions[135] = [] := rfl
@[simp] theorem allowAt135 (s : State) : allowed s 135 = (True) := rfl
@[simp] theorem accessAt136 (s : State) : accesses s instructions[136] = [.read (s.readReg64 .x3+312) 8] := rfl
@[simp] theorem allowAt136 (s : State) : allowed s 136 = (s.mem.canRead (address (r64 s .x3) 312) 8 = true) := rfl
@[simp] theorem accessAt137 (s : State) : accesses s instructions[137] = [.write (s.sp+72) 8] := rfl
@[simp] theorem allowAt137 (s : State) : allowed s 137 = (s.spAligned = true ∧ s.mem.canWrite (address s.sp 72) 8 = true) := rfl
@[simp] theorem accessAt138 (s : State) : accesses s instructions[138] = [.read (s.readReg64 .x3+288) 8] := rfl
@[simp] theorem allowAt138 (s : State) : allowed s 138 = (s.mem.canRead (address (r64 s .x3) 288) 8 = true) := rfl
@[simp] theorem accessAt139 (s : State) : accesses s instructions[139] = [.write (s.sp+80) 8] := rfl
@[simp] theorem allowAt139 (s : State) : allowed s 139 = (s.spAligned = true ∧ s.mem.canWrite (address s.sp 80) 8 = true) := rfl
@[simp] theorem accessAt140 (s : State) : accesses s instructions[140] = [.read (s.sp+48) 8] := rfl
@[simp] theorem allowAt140 (s : State) : allowed s 140 = (s.spAligned = true ∧ s.mem.canRead (address s.sp 48) 8 = true) := rfl
@[simp] theorem accessAt141 (s : State) : accesses s instructions[141] = [.write (s.sp+96) 8] := rfl
@[simp] theorem allowAt141 (s : State) : allowed s 141 = (s.spAligned = true ∧ s.mem.canWrite (address s.sp 96) 8 = true) := rfl
@[simp] theorem accessAt142 (s : State) : accesses s instructions[142] = [] := rfl
@[simp] theorem allowAt142 (s : State) : allowed s 142 = (True) := rfl
@[simp] theorem accessAt143 (s : State) : accesses s instructions[143] = [.write (s.sp+104) 8] := rfl
@[simp] theorem allowAt143 (s : State) : allowed s 143 = (s.spAligned = true ∧ s.mem.canWrite (address s.sp 104) 8 = true) := rfl
@[simp] theorem accessAt144 (s : State) : accesses s instructions[144] = [.read (s.readReg64 .x4+1528) 8] := rfl
@[simp] theorem allowAt144 (s : State) : allowed s 144 = (s.mem.canRead (address (r64 s .x4) 1528) 8 = true) := rfl
@[simp] theorem accessAt145 (s : State) : accesses s instructions[145] = [.write (s.sp+176) 8] := rfl
@[simp] theorem allowAt145 (s : State) : allowed s 145 = (s.spAligned = true ∧ s.mem.canWrite (address s.sp 176) 8 = true) := rfl
@[simp] theorem accessAt146 (s : State) : accesses s instructions[146] = [.read (s.readReg64 .x4+1544) 8] := rfl
@[simp] theorem allowAt146 (s : State) : allowed s 146 = (s.mem.canRead (address (r64 s .x4) 1544) 8 = true) := rfl
@[simp] theorem accessAt147 (s : State) : accesses s instructions[147] = [.write (s.sp+184) 8] := rfl
@[simp] theorem allowAt147 (s : State) : allowed s 147 = (s.spAligned = true ∧ s.mem.canWrite (address s.sp 184) 8 = true) := rfl
@[simp] theorem accessAt148 (s : State) : accesses s instructions[148] = [.read (s.readReg64 .x3+24) 8] := rfl
@[simp] theorem allowAt148 (s : State) : allowed s 148 = (s.mem.canRead (address (r64 s .x3) 24) 8 = true) := rfl
@[simp] theorem accessAt149 (s : State) : accesses s instructions[149] = [.write (s.sp+128) 8] := rfl
@[simp] theorem allowAt149 (s : State) : allowed s 149 = (s.spAligned = true ∧ s.mem.canWrite (address s.sp 128) 8 = true) := rfl
@[simp] theorem accessAt150 (s : State) : accesses s instructions[150] = [.read (s.readReg64 .x3+96) 8] := rfl
@[simp] theorem allowAt150 (s : State) : allowed s 150 = (s.mem.canRead (address (r64 s .x3) 96) 8 = true) := rfl
@[simp] theorem accessAt151 (s : State) : accesses s instructions[151] = [.write (s.sp+136) 8] := rfl
@[simp] theorem allowAt151 (s : State) : allowed s 151 = (s.spAligned = true ∧ s.mem.canWrite (address s.sp 136) 8 = true) := rfl
@[simp] theorem accessAt152 (s : State) : accesses s instructions[152] = [.read (s.readReg64 .x3+104) 8] := rfl
@[simp] theorem allowAt152 (s : State) : allowed s 152 = (s.mem.canRead (address (r64 s .x3) 104) 8 = true) := rfl
@[simp] theorem accessAt153 (s : State) : accesses s instructions[153] = [.write (s.sp+144) 8] := rfl
@[simp] theorem allowAt153 (s : State) : allowed s 153 = (s.spAligned = true ∧ s.mem.canWrite (address s.sp 144) 8 = true) := rfl
@[simp] theorem accessAt154 (s : State) : accesses s instructions[154] = [.read (s.readReg64 .x3+0) 8] := rfl
@[simp] theorem allowAt154 (s : State) : allowed s 154 = (s.mem.canRead (address (r64 s .x3) 0) 8 = true) := rfl
@[simp] theorem accessAt155 (s : State) : accesses s instructions[155] = [] := rfl
@[simp] theorem allowAt155 (s : State) : allowed s 155 = (True) := rfl
@[simp] theorem accessAt156 (s : State) : accesses s instructions[156] = [] := rfl
@[simp] theorem allowAt156 (s : State) : allowed s 156 = (True) := rfl
@[simp] theorem accessAt157 (s : State) : accesses s instructions[157] = [.write (s.sp+152) 8] := rfl
@[simp] theorem allowAt157 (s : State) : allowed s 157 = (s.spAligned = true ∧ s.mem.canWrite (address s.sp 152) 8 = true) := rfl
@[simp] theorem accessAt158 (s : State) : accesses s instructions[158] = [] := rfl
@[simp] theorem allowAt158 (s : State) : allowed s 158 = (True) := rfl
@[simp] theorem accessAt159 (s : State) : accesses s instructions[159] = [.write (s.sp+192) 8] := rfl
@[simp] theorem allowAt159 (s : State) : allowed s 159 = (s.spAligned = true ∧ s.mem.canWrite (address s.sp 192) 8 = true) := rfl
@[simp] theorem accessAt160 (s : State) : accesses s instructions[160] = [.read (s.readReg64 .x3+120) 8] := rfl
@[simp] theorem allowAt160 (s : State) : allowed s 160 = (s.mem.canRead (address (r64 s .x3) 120) 8 = true) := rfl
@[simp] theorem accessAt161 (s : State) : accesses s instructions[161] = [.write (s.sp+168) 8] := rfl
@[simp] theorem allowAt161 (s : State) : allowed s 161 = (s.spAligned = true ∧ s.mem.canWrite (address s.sp 168) 8 = true) := rfl
@[simp] theorem accessAt162 (s : State) : accesses s instructions[162] = [.read (s.readReg64 .x0+1312) 8] := rfl
@[simp] theorem allowAt162 (s : State) : allowed s 162 = (s.mem.canRead (address (r64 s .x0) 1312) 8 = true) := rfl
@[simp] theorem accessAt163 (s : State) : accesses s instructions[163] = [] := rfl
@[simp] theorem allowAt163 (s : State) : allowed s 163 = (True) := rfl
@[simp] theorem accessAt164 (s : State) : accesses s instructions[164] = [] := rfl
@[simp] theorem allowAt164 (s : State) : allowed s 164 = (True) := rfl
@[simp] theorem accessAt165 (s : State) : accesses s instructions[165] = [] := rfl
@[simp] theorem allowAt165 (s : State) : allowed s 165 = (True) := rfl
@[simp] theorem accessAt166 (s : State) : accesses s instructions[166] = [] := rfl
@[simp] theorem allowAt166 (s : State) : allowed s 166 = (True) := rfl
@[simp] theorem accessAt167 (s : State) : accesses s instructions[167] = [] := rfl
@[simp] theorem allowAt167 (s : State) : allowed s 167 = (True) := rfl
@[simp] theorem accessAt168 (s : State) : accesses s instructions[168] = [] := rfl
@[simp] theorem allowAt168 (s : State) : allowed s 168 = (True) := rfl
@[simp] theorem accessAt169 (s : State) : accesses s instructions[169] = [.write (s.sp+104) 8] := rfl
@[simp] theorem allowAt169 (s : State) : allowed s 169 = (s.spAligned = true ∧ s.mem.canWrite (address s.sp 104) 8 = true) := rfl
@[simp] theorem accessAt170 (s : State) : accesses s instructions[170] = [.read (s.readReg64 .x3+112) 8] := rfl
@[simp] theorem allowAt170 (s : State) : allowed s 170 = (s.mem.canRead (address (r64 s .x3) 112) 8 = true) := rfl
@[simp] theorem accessAt171 (s : State) : accesses s instructions[171] = [.write (s.sp+160) 8] := rfl
@[simp] theorem allowAt171 (s : State) : allowed s 171 = (s.spAligned = true ∧ s.mem.canWrite (address s.sp 160) 8 = true) := rfl
@[simp] theorem accessAt172 (s : State) : accesses s instructions[172] = [] := rfl
@[simp] theorem allowAt172 (s : State) : allowed s 172 = (True) := rfl
@[simp] theorem accessAt173 (s : State) : accesses s instructions[173] = [.write (s.sp+112) 8] := rfl
@[simp] theorem allowAt173 (s : State) : allowed s 173 = (s.spAligned = true ∧ s.mem.canWrite (address s.sp 112) 8 = true) := rfl
@[simp] theorem accessAt174 (s : State) : accesses s instructions[174] = [] := rfl
@[simp] theorem allowAt174 (s : State) : allowed s 174 = (True) := rfl
@[simp] theorem accessAt175 (s : State) : accesses s instructions[175] = [] := rfl
@[simp] theorem allowAt175 (s : State) : allowed s 175 = (True) := rfl
@[simp] theorem accessAt176 (s : State) : accesses s instructions[176] = [] := rfl
@[simp] theorem allowAt176 (s : State) : allowed s 176 = (True) := rfl
@[simp] theorem accessAt177 (s : State) : accesses s instructions[177] = [] := rfl
@[simp] theorem allowAt177 (s : State) : allowed s 177 = (True) := rfl
@[simp] theorem accessAt178 (s : State) : accesses s instructions[178] = [] := rfl
@[simp] theorem allowAt178 (s : State) : allowed s 178 = (True) := rfl
@[simp] theorem accessAt179 (s : State) : accesses s instructions[179] = [] := rfl
@[simp] theorem allowAt179 (s : State) : allowed s 179 = (True) := rfl
@[simp] theorem accessAt180 (s : State) : accesses s instructions[180] = [.write (s.sp+112) 8] := rfl
@[simp] theorem allowAt180 (s : State) : allowed s 180 = (s.spAligned = true ∧ s.mem.canWrite (address s.sp 112) 8 = true) := rfl
@[simp] theorem accessAt181 (s : State) : accesses s instructions[181] = [] := rfl
@[simp] theorem allowAt181 (s : State) : allowed s 181 = (True) := rfl
@[simp] theorem accessAt182 (s : State) : accesses s instructions[182] = [.write (s.sp+120) 8] := rfl
@[simp] theorem allowAt182 (s : State) : allowed s 182 = (s.spAligned = true ∧ s.mem.canWrite (address s.sp 120) 8 = true) := rfl
@[simp] theorem accessAt183 (s : State) : accesses s instructions[183] = [.read (s.readReg64 .x3+32) 8] := rfl
@[simp] theorem allowAt183 (s : State) : allowed s 183 = (s.mem.canRead (address (r64 s .x3) 32) 8 = true) := rfl
@[simp] theorem accessAt184 (s : State) : accesses s instructions[184] = [] := rfl
@[simp] theorem allowAt184 (s : State) : allowed s 184 = (True) := rfl
@[simp] theorem accessAt185 (s : State) : accesses s instructions[185] = [] := rfl
@[simp] theorem allowAt185 (s : State) : allowed s 185 = (True) := rfl
@[simp] theorem accessAt186 (s : State) : accesses s instructions[186] = [] := rfl
@[simp] theorem allowAt186 (s : State) : allowed s 186 = (True) := rfl
@[simp] theorem accessAt187 (s : State) : accesses s instructions[187] = [.read (s.readReg64 .x3+56) 8] := rfl
@[simp] theorem allowAt187 (s : State) : allowed s 187 = (s.mem.canRead (address (r64 s .x3) 56) 8 = true) := rfl
@[simp] theorem accessAt188 (s : State) : accesses s instructions[188] = [] := rfl
@[simp] theorem allowAt188 (s : State) : allowed s 188 = (True) := rfl
@[simp] theorem accessAt189 (s : State) : accesses s instructions[189] = [] := rfl
@[simp] theorem allowAt189 (s : State) : allowed s 189 = (True) := rfl
@[simp] theorem accessAt190 (s : State) : accesses s instructions[190] = [] := rfl
@[simp] theorem allowAt190 (s : State) : allowed s 190 = (True) := rfl
@[simp] theorem accessAt191 (s : State) : accesses s instructions[191] = [] := rfl
@[simp] theorem allowAt191 (s : State) : allowed s 191 = (True) := rfl
@[simp] theorem accessAt192 (s : State) : accesses s instructions[192] = [.read (s.readReg64 .x0+1328) 8] := rfl
@[simp] theorem allowAt192 (s : State) : allowed s 192 = (s.mem.canRead (address (r64 s .x0) 1328) 8 = true) := rfl
@[simp] theorem accessAt193 (s : State) : accesses s instructions[193] = [] := rfl
@[simp] theorem allowAt193 (s : State) : allowed s 193 = (True) := rfl
@[simp] theorem accessAt194 (s : State) : accesses s instructions[194] = [.write (s.sp+120) 8] := rfl
@[simp] theorem allowAt194 (s : State) : allowed s 194 = (s.spAligned = true ∧ s.mem.canWrite (address s.sp 120) 8 = true) := rfl
@[simp] theorem accessAt195 (s : State) : accesses s instructions[195] = [] := rfl
@[simp] theorem allowAt195 (s : State) : allowed s 195 = (True) := rfl
@[simp] theorem accessAt196 (s : State) : accesses s instructions[196] = [.read (s.readReg64 .x6+80) 8] := rfl
@[simp] theorem allowAt196 (s : State) : allowed s 196 = (s.mem.canRead (address (r64 s .x6) 80) 8 = true) := rfl
@[simp] theorem accessAt197 (s : State) : accesses s instructions[197] = [.write (s.sp+200) 8] := rfl
@[simp] theorem allowAt197 (s : State) : allowed s 197 = (s.spAligned = true ∧ s.mem.canWrite (address s.sp 200) 8 = true) := rfl
@[simp] theorem accessAt198 (s : State) : accesses s instructions[198] = [.read (s.readReg64 .x6+88) 8] := rfl
@[simp] theorem allowAt198 (s : State) : allowed s 198 = (s.mem.canRead (address (r64 s .x6) 88) 8 = true) := rfl
@[simp] theorem accessAt199 (s : State) : accesses s instructions[199] = [.write (s.sp+208) 8] := rfl
@[simp] theorem allowAt199 (s : State) : allowed s 199 = (s.spAligned = true ∧ s.mem.canWrite (address s.sp 208) 8 = true) := rfl
@[simp] theorem accessAt200 (s : State) : accesses s instructions[200] = [.read (s.readReg64 .x6+72) 8] := rfl
@[simp] theorem allowAt200 (s : State) : allowed s 200 = (s.mem.canRead (address (r64 s .x6) 72) 8 = true) := rfl
@[simp] theorem accessAt201 (s : State) : accesses s instructions[201] = [.write (s.sp+216) 8] := rfl
@[simp] theorem allowAt201 (s : State) : allowed s 201 = (s.spAligned = true ∧ s.mem.canWrite (address s.sp 216) 8 = true) := rfl
@[simp] theorem accessAt202 (s : State) : accesses s instructions[202] = [] := rfl
@[simp] theorem allowAt202 (s : State) : allowed s 202 = (s.spAligned = true) := rfl
@[simp] theorem accessAt203 (s : State) : accesses s instructions[203] = [.read (s.sp+24) 8] := rfl
@[simp] theorem allowAt203 (s : State) : allowed s 203 = (s.spAligned = true ∧ s.mem.canRead (address s.sp 24) 8 = true) := rfl
@[simp] theorem accessAt204 (s : State) : accesses s instructions[204] = [] := rfl
@[simp] theorem allowAt204 (s : State) : allowed s 204 = (True) := rfl
@[simp] theorem accessAt205 (s : State) : accesses s instructions[205] = [] := rfl
@[simp] theorem allowAt205 (s : State) : allowed s 205 = (True) := rfl
@[simp] theorem accessAt206 (s : State) : accesses s instructions[206] = [] := rfl
@[simp] theorem allowAt206 (s : State) : allowed s 206 = (True) := rfl
@[simp] theorem accessAt207 (s : State) : accesses s instructions[207] = [.write (s.readReg64 .x4+1464) 8] := rfl
@[simp] theorem allowAt207 (s : State) : allowed s 207 = (s.mem.canWrite (address (r64 s .x4) 1464) 8 = true) := rfl
@[simp] theorem accessAt208 (s : State) : accesses s instructions[208] = [.read (s.sp+104) 8] := rfl
@[simp] theorem allowAt208 (s : State) : allowed s 208 = (s.spAligned = true ∧ s.mem.canRead (address s.sp 104) 8 = true) := rfl
@[simp] theorem accessAt209 (s : State) : accesses s instructions[209] = [] := rfl
@[simp] theorem allowAt209 (s : State) : allowed s 209 = (True) := rfl
@[simp] theorem accessAt210 (s : State) : accesses s instructions[210] = [] := rfl
@[simp] theorem allowAt210 (s : State) : allowed s 210 = (True) := rfl
@[simp] theorem accessAt211 (s : State) : accesses s instructions[211] = [.read (s.sp+40) 8] := rfl
@[simp] theorem allowAt211 (s : State) : allowed s 211 = (s.spAligned = true ∧ s.mem.canRead (address s.sp 40) 8 = true) := rfl
@[simp] theorem accessAt212 (s : State) : accesses s instructions[212] = [.write (s.readReg64 .x4+1472) 8] := rfl
@[simp] theorem allowAt212 (s : State) : allowed s 212 = (s.mem.canWrite (address (r64 s .x4) 1472) 8 = true) := rfl
@[simp] theorem accessAt213 (s : State) : accesses s instructions[213] = [] := rfl
@[simp] theorem allowAt213 (s : State) : allowed s 213 = (True) := rfl
@[simp] theorem accessAt214 (s : State) : accesses s instructions[214] = [.read (s.sp+112) 8] := rfl
@[simp] theorem allowAt214 (s : State) : allowed s 214 = (s.spAligned = true ∧ s.mem.canRead (address s.sp 112) 8 = true) := rfl
@[simp] theorem accessAt215 (s : State) : accesses s instructions[215] = [] := rfl
@[simp] theorem allowAt215 (s : State) : allowed s 215 = (True) := rfl
@[simp] theorem accessAt216 (s : State) : accesses s instructions[216] = [] := rfl
@[simp] theorem allowAt216 (s : State) : allowed s 216 = (True) := rfl
@[simp] theorem accessAt217 (s : State) : accesses s instructions[217] = [] := rfl
@[simp] theorem allowAt217 (s : State) : allowed s 217 = (True) := rfl
@[simp] theorem accessAt218 (s : State) : accesses s instructions[218] = [.read (s.readReg64 .x4+1496) 8] := rfl
@[simp] theorem allowAt218 (s : State) : allowed s 218 = (s.mem.canRead (address (r64 s .x4) 1496) 8 = true) := rfl
@[simp] theorem accessAt219 (s : State) : accesses s instructions[219] = [] := rfl
@[simp] theorem allowAt219 (s : State) : allowed s 219 = (True) := rfl
@[simp] theorem accessAt220 (s : State) : accesses s instructions[220] = [] := rfl
@[simp] theorem allowAt220 (s : State) : allowed s 220 = (True) := rfl
@[simp] theorem accessAt221 (s : State) : accesses s instructions[221] = [] := rfl
@[simp] theorem allowAt221 (s : State) : allowed s 221 = (True) := rfl
@[simp] theorem accessAt222 (s : State) : accesses s instructions[222] = [] := rfl
@[simp] theorem allowAt222 (s : State) : allowed s 222 = (True) := rfl
@[simp] theorem accessAt223 (s : State) : accesses s instructions[223] = [] := rfl
@[simp] theorem allowAt223 (s : State) : allowed s 223 = (True) := rfl
@[simp] theorem accessAt224 (s : State) : accesses s instructions[224] = [] := rfl
@[simp] theorem allowAt224 (s : State) : allowed s 224 = (True) := rfl
@[simp] theorem accessAt225 (s : State) : accesses s instructions[225] = [.read (s.readReg64 .x4+1504) 8] := rfl
@[simp] theorem allowAt225 (s : State) : allowed s 225 = (s.mem.canRead (address (r64 s .x4) 1504) 8 = true) := rfl
@[simp] theorem accessAt226 (s : State) : accesses s instructions[226] = [] := rfl
@[simp] theorem allowAt226 (s : State) : allowed s 226 = (True) := rfl
@[simp] theorem accessAt227 (s : State) : accesses s instructions[227] = [] := rfl
@[simp] theorem allowAt227 (s : State) : allowed s 227 = (True) := rfl
@[simp] theorem accessAt228 (s : State) : accesses s instructions[228] = [] := rfl
@[simp] theorem allowAt228 (s : State) : allowed s 228 = (True) := rfl
@[simp] theorem accessAt229 (s : State) : accesses s instructions[229] = [.write (s.readReg64 .x4+1504) 8] := rfl
@[simp] theorem allowAt229 (s : State) : allowed s 229 = (s.mem.canWrite (address (r64 s .x4) 1504) 8 = true) := rfl
@[simp] theorem accessAt230 (s : State) : accesses s instructions[230] = [] := rfl
@[simp] theorem allowAt230 (s : State) : allowed s 230 = (True) := rfl
@[simp] theorem accessAt231 (s : State) : accesses s instructions[231] = [.read (s.readReg64 .x4+1504) 8] := rfl
@[simp] theorem allowAt231 (s : State) : allowed s 231 = (s.mem.canRead (address (r64 s .x4) 1504) 8 = true) := rfl
@[simp] theorem accessAt232 (s : State) : accesses s instructions[232] = [] := rfl
@[simp] theorem allowAt232 (s : State) : allowed s 232 = (True) := rfl
@[simp] theorem accessAt233 (s : State) : accesses s instructions[233] = [] := rfl
@[simp] theorem allowAt233 (s : State) : allowed s 233 = (True) := rfl
@[simp] theorem accessAt234 (s : State) : accesses s instructions[234] = [] := rfl
@[simp] theorem allowAt234 (s : State) : allowed s 234 = (True) := rfl
@[simp] theorem accessAt235 (s : State) : accesses s instructions[235] = [] := rfl
@[simp] theorem allowAt235 (s : State) : allowed s 235 = (True) := rfl
@[simp] theorem accessAt236 (s : State) : accesses s instructions[236] = [.write (s.readReg64 .x4+1504) 8] := rfl
@[simp] theorem allowAt236 (s : State) : allowed s 236 = (s.mem.canWrite (address (r64 s .x4) 1504) 8 = true) := rfl
@[simp] theorem accessAt237 (s : State) : accesses s instructions[237] = [] := rfl
@[simp] theorem allowAt237 (s : State) : allowed s 237 = (True) := rfl
@[simp] theorem accessAt238 (s : State) : accesses s instructions[238] = [] := rfl
@[simp] theorem allowAt238 (s : State) : allowed s 238 = (True) := rfl
@[simp] theorem accessAt239 (s : State) : accesses s instructions[239] = [] := rfl
@[simp] theorem allowAt239 (s : State) : allowed s 239 = (True) := rfl
@[simp] theorem accessAt240 (s : State) : accesses s instructions[240] = [.read (s.readReg64 .x4+1512) 8] := rfl
@[simp] theorem allowAt240 (s : State) : allowed s 240 = (s.mem.canRead (address (r64 s .x4) 1512) 8 = true) := rfl
@[simp] theorem accessAt241 (s : State) : accesses s instructions[241] = [] := rfl
@[simp] theorem allowAt241 (s : State) : allowed s 241 = (True) := rfl
@[simp] theorem accessAt242 (s : State) : accesses s instructions[242] = [] := rfl
@[simp] theorem allowAt242 (s : State) : allowed s 242 = (True) := rfl
@[simp] theorem accessAt243 (s : State) : accesses s instructions[243] = [] := rfl
@[simp] theorem allowAt243 (s : State) : allowed s 243 = (True) := rfl
@[simp] theorem accessAt244 (s : State) : accesses s instructions[244] = [.write (s.readReg64 .x4+1512) 8] := rfl
@[simp] theorem allowAt244 (s : State) : allowed s 244 = (s.mem.canWrite (address (r64 s .x4) 1512) 8 = true) := rfl
@[simp] theorem accessAt245 (s : State) : accesses s instructions[245] = [] := rfl
@[simp] theorem allowAt245 (s : State) : allowed s 245 = (True) := rfl
@[simp] theorem accessAt246 (s : State) : accesses s instructions[246] = [.read (s.readReg64 .x4+1512) 8] := rfl
@[simp] theorem allowAt246 (s : State) : allowed s 246 = (s.mem.canRead (address (r64 s .x4) 1512) 8 = true) := rfl
@[simp] theorem accessAt247 (s : State) : accesses s instructions[247] = [] := rfl
@[simp] theorem allowAt247 (s : State) : allowed s 247 = (True) := rfl
@[simp] theorem accessAt248 (s : State) : accesses s instructions[248] = [] := rfl
@[simp] theorem allowAt248 (s : State) : allowed s 248 = (True) := rfl
@[simp] theorem accessAt249 (s : State) : accesses s instructions[249] = [] := rfl
@[simp] theorem allowAt249 (s : State) : allowed s 249 = (True) := rfl
@[simp] theorem accessAt250 (s : State) : accesses s instructions[250] = [] := rfl
@[simp] theorem allowAt250 (s : State) : allowed s 250 = (True) := rfl
@[simp] theorem accessAt251 (s : State) : accesses s instructions[251] = [.write (s.readReg64 .x4+1512) 8] := rfl
@[simp] theorem allowAt251 (s : State) : allowed s 251 = (s.mem.canWrite (address (r64 s .x4) 1512) 8 = true) := rfl
@[simp] theorem accessAt252 (s : State) : accesses s instructions[252] = [] := rfl
@[simp] theorem allowAt252 (s : State) : allowed s 252 = (True) := rfl
@[simp] theorem accessAt253 (s : State) : accesses s instructions[253] = [.write (s.readReg64 .x4+1496) 8] := rfl
@[simp] theorem allowAt253 (s : State) : allowed s 253 = (s.mem.canWrite (address (r64 s .x4) 1496) 8 = true) := rfl
@[simp] theorem accessAt254 (s : State) : accesses s instructions[254] = [] := rfl
@[simp] theorem allowAt254 (s : State) : allowed s 254 = (True) := rfl
@[simp] theorem accessAt255 (s : State) : accesses s instructions[255] = [.read (s.sp+16) 8] := rfl
@[simp] theorem allowAt255 (s : State) : allowed s 255 = (s.spAligned = true ∧ s.mem.canRead (address s.sp 16) 8 = true) := rfl
@[simp] theorem accessAt256 (s : State) : accesses s instructions[256] = [.read (s.sp+56) 8] := rfl
@[simp] theorem allowAt256 (s : State) : allowed s 256 = (s.spAligned = true ∧ s.mem.canRead (address s.sp 56) 8 = true) := rfl
@[simp] theorem accessAt257 (s : State) : accesses s instructions[257] = [.read (s.sp+24) 8] := rfl
@[simp] theorem allowAt257 (s : State) : allowed s 257 = (s.spAligned = true ∧ s.mem.canRead (address s.sp 24) 8 = true) := rfl
@[simp] theorem accessAt258 (s : State) : accesses s instructions[258] = [.read (s.sp+32) 8] := rfl
@[simp] theorem allowAt258 (s : State) : allowed s 258 = (s.spAligned = true ∧ s.mem.canRead (address s.sp 32) 8 = true) := rfl
@[simp] theorem accessAt259 (s : State) : accesses s instructions[259] = [] := rfl
@[simp] theorem allowAt259 (s : State) : allowed s 259 = (True) := rfl
@[simp] theorem accessAt260 (s : State) : accesses s instructions[260] = [] := rfl
@[simp] theorem allowAt260 (s : State) : allowed s 260 = (True) := rfl
@[simp] theorem accessAt261 (s : State) : accesses s instructions[261] = [.read s.sp 8,.read (s.sp+8) 8] := rfl
@[simp] theorem allowAt261 (s : State) : allowed s 261 = (s.spAligned = true ∧ s.mem.canRead (address s.sp 0) 8 = true ∧ s.mem.canRead (address s.sp 8) 8 = true) := rfl
@[simp] theorem accessAt262 (s : State) : accesses s instructions[262] = [] := rfl
@[simp] theorem allowAt262 (s : State) : allowed s 262 = (True) := rfl

end Libp2p.YamuxFrame.ARM64
