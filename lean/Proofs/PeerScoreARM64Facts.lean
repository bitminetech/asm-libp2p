import Proofs.PeerScoreARM64View
namespace Libp2p.PeerScore.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

variable {c : Call} {s t u : State} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false

@[simp] theorem accessAt0 (s : State) : accesses s instructions[0] = [.write (s.sp+(-160)) 8,.write (s.sp+(-160)+8) 8] := rfl
@[simp] theorem allowAt0 (s : State) : allowed s 0 = (s.spAligned = true ∧ s.mem.canWrite (address (s.sp - 160) 0) 8 = true ∧ s.mem.canWrite (address (s.sp - 160) 8) 8 = true) := rfl
@[simp] theorem accessAt1 (s : State) : accesses s instructions[1] = [] := rfl
@[simp] theorem allowAt1 (s : State) : allowed s 1 = (s.spAligned = true) := rfl
@[simp] theorem accessAt2 (s : State) : accesses s instructions[2] = [.write (s.sp+16) 8,.write (s.sp+16+8) 8] := rfl
@[simp] theorem allowAt2 (s : State) : allowed s 2 = (s.spAligned = true ∧ s.mem.canWrite (address s.sp 16) 8 = true ∧ s.mem.canWrite (address s.sp 24) 8 = true) := rfl
@[simp] theorem accessAt3 (s : State) : accesses s instructions[3] = [.write (s.sp+32) 8,.write (s.sp+32+8) 8] := rfl
@[simp] theorem allowAt3 (s : State) : allowed s 3 = (s.spAligned = true ∧ s.mem.canWrite (address s.sp 32) 8 = true ∧ s.mem.canWrite (address s.sp 40) 8 = true) := rfl
@[simp] theorem accessAt4 (s : State) : accesses s instructions[4] = [.write (s.sp+48) 8,.write (s.sp+48+8) 8] := rfl
@[simp] theorem allowAt4 (s : State) : allowed s 4 = (s.spAligned = true ∧ s.mem.canWrite (address s.sp 48) 8 = true ∧ s.mem.canWrite (address s.sp 56) 8 = true) := rfl
@[simp] theorem accessAt5 (s : State) : accesses s instructions[5] = [.write (s.sp+64) 8,.write (s.sp+64+8) 8] := rfl
@[simp] theorem allowAt5 (s : State) : allowed s 5 = (s.spAligned = true ∧ s.mem.canWrite (address s.sp 64) 8 = true ∧ s.mem.canWrite (address s.sp 72) 8 = true) := rfl
@[simp] theorem accessAt6 (s : State) : accesses s instructions[6] = [.write (s.sp+80) 8,.write (s.sp+80+8) 8] := rfl
@[simp] theorem allowAt6 (s : State) : allowed s 6 = (s.spAligned = true ∧ s.mem.canWrite (address s.sp 80) 8 = true ∧ s.mem.canWrite (address s.sp 88) 8 = true) := rfl
@[simp] theorem accessAt7 (s : State) : accesses s instructions[7] = [] := rfl
@[simp] theorem allowAt7 (s : State) : allowed s 7 = (True) := rfl
@[simp] theorem accessAt8 (s : State) : accesses s instructions[8] = [] := rfl
@[simp] theorem allowAt8 (s : State) : allowed s 8 = (True) := rfl
@[simp] theorem accessAt9 (s : State) : accesses s instructions[9] = [.read ((r64 s .x2)+0) 8] := rfl
@[simp] theorem allowAt9 (s : State) : allowed s 9 = (s.mem.canRead (address (r64 s .x2) 0) 8 = true) := rfl
@[simp] theorem accessAt10 (s : State) : accesses s instructions[10] = [] := rfl
@[simp] theorem allowAt10 (s : State) : allowed s 10 = (True) := rfl
@[simp] theorem accessAt11 (s : State) : accesses s instructions[11] = [] := rfl
@[simp] theorem allowAt11 (s : State) : allowed s 11 = (True) := rfl
@[simp] theorem accessAt12 (s : State) : accesses s instructions[12] = [] := rfl
@[simp] theorem allowAt12 (s : State) : allowed s 12 = (True) := rfl
@[simp] theorem accessAt13 (s : State) : accesses s instructions[13] = [.read ((r64 s .x27)+920) 8] := rfl
@[simp] theorem allowAt13 (s : State) : allowed s 13 = (s.mem.canRead (address (r64 s .x27) 920) 8 = true) := rfl
@[simp] theorem accessAt14 (s : State) : accesses s instructions[14] = [] := rfl
@[simp] theorem allowAt14 (s : State) : allowed s 14 = (True) := rfl
@[simp] theorem accessAt15 (s : State) : accesses s instructions[15] = [] := rfl
@[simp] theorem allowAt15 (s : State) : allowed s 15 = (True) := rfl
@[simp] theorem accessAt16 (s : State) : accesses s instructions[16] = [.write (s.sp+112) 8] := rfl
@[simp] theorem allowAt16 (s : State) : allowed s 16 = (s.spAligned = true ∧ s.mem.canWrite (address s.sp 112) 8 = true) := rfl
@[simp] theorem accessAt17 (s : State) : accesses s instructions[17] = [] := rfl
@[simp] theorem allowAt17 (s : State) : allowed s 17 = (True) := rfl
@[simp] theorem accessAt18 (s : State) : accesses s instructions[18] = [] := rfl
@[simp] theorem allowAt18 (s : State) : allowed s 18 = (s.spAligned = true) := rfl
@[simp] theorem accessAt19 (s : State) : accesses s instructions[19] = [] := rfl
@[simp] theorem allowAt19 (s : State) : allowed s 19 = (s.spAligned = true) := rfl
@[simp] theorem accessAt20 (s : State) : accesses s instructions[20] = [] := rfl
@[simp] theorem allowAt20 (s : State) : allowed s 20 = (True) := rfl
@[simp] theorem accessAt21 (s : State) : accesses s instructions[21] = [.read (s.sp+120) 8] := rfl
@[simp] theorem allowAt21 (s : State) : allowed s 21 = (s.spAligned = true ∧ s.mem.canRead (address s.sp 120) 8 = true) := rfl
@[simp] theorem accessAt22 (s : State) : accesses s instructions[22] = [] := rfl
@[simp] theorem allowAt22 (s : State) : allowed s 22 = (True) := rfl
@[simp] theorem accessAt23 (s : State) : accesses s instructions[23] = [] := rfl
@[simp] theorem allowAt23 (s : State) : allowed s 23 = (True) := rfl
@[simp] theorem accessAt24 (s : State) : accesses s instructions[24] = [.read ((r64 s .x27)+1352) 8] := rfl
@[simp] theorem allowAt24 (s : State) : allowed s 24 = (s.mem.canRead (address (r64 s .x27) 1352) 8 = true) := rfl
@[simp] theorem accessAt25 (s : State) : accesses s instructions[25] = [] := rfl
@[simp] theorem allowAt25 (s : State) : allowed s 25 = (True) := rfl
@[simp] theorem accessAt26 (s : State) : accesses s instructions[26] = [] := rfl
@[simp] theorem allowAt26 (s : State) : allowed s 26 = (True) := rfl
@[simp] theorem accessAt27 (s : State) : accesses s instructions[27] = [] := rfl
@[simp] theorem allowAt27 (s : State) : allowed s 27 = (True) := rfl
@[simp] theorem accessAt28 (s : State) : accesses s instructions[28] = [.write (s.sp+128) 8] := rfl
@[simp] theorem allowAt28 (s : State) : allowed s 28 = (s.spAligned = true ∧ s.mem.canWrite (address s.sp 128) 8 = true) := rfl
@[simp] theorem accessAt29 (s : State) : accesses s instructions[29] = [] := rfl
@[simp] theorem allowAt29 (s : State) : allowed s 29 = (True) := rfl
@[simp] theorem accessAt30 (s : State) : accesses s instructions[30] = [] := rfl
@[simp] theorem allowAt30 (s : State) : allowed s 30 = (s.spAligned = true) := rfl
@[simp] theorem accessAt31 (s : State) : accesses s instructions[31] = [] := rfl
@[simp] theorem allowAt31 (s : State) : allowed s 31 = (s.spAligned = true) := rfl
@[simp] theorem accessAt32 (s : State) : accesses s instructions[32] = [] := rfl
@[simp] theorem allowAt32 (s : State) : allowed s 32 = (True) := rfl
@[simp] theorem accessAt33 (s : State) : accesses s instructions[33] = [.read (s.sp+136) 8] := rfl
@[simp] theorem allowAt33 (s : State) : allowed s 33 = (s.spAligned = true ∧ s.mem.canRead (address s.sp 136) 8 = true) := rfl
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
@[simp] theorem accessAt39 (s : State) : accesses s instructions[39] = [.write (s.sp+128) 8] := rfl
@[simp] theorem allowAt39 (s : State) : allowed s 39 = (s.spAligned = true ∧ s.mem.canWrite (address s.sp 128) 8 = true) := rfl
@[simp] theorem accessAt40 (s : State) : accesses s instructions[40] = [.write (s.sp+136) 8] := rfl
@[simp] theorem allowAt40 (s : State) : allowed s 40 = (s.spAligned = true ∧ s.mem.canWrite (address s.sp 136) 8 = true) := rfl
@[simp] theorem accessAt41 (s : State) : accesses s instructions[41] = [.write (s.sp+152) 8] := rfl
@[simp] theorem allowAt41 (s : State) : allowed s 41 = (s.spAligned = true ∧ s.mem.canWrite (address s.sp 152) 8 = true) := rfl
@[simp] theorem accessAt42 (s : State) : accesses s instructions[42] = [] := rfl
@[simp] theorem allowAt42 (s : State) : allowed s 42 = (True) := rfl
@[simp] theorem accessAt43 (s : State) : accesses s instructions[43] = [] := rfl
@[simp] theorem allowAt43 (s : State) : allowed s 43 = (s.spAligned = true) := rfl
@[simp] theorem accessAt44 (s : State) : accesses s instructions[44] = [] := rfl
@[simp] theorem allowAt44 (s : State) : allowed s 44 = (s.spAligned = true) := rfl
@[simp] theorem accessAt45 (s : State) : accesses s instructions[45] = [] := rfl
@[simp] theorem allowAt45 (s : State) : allowed s 45 = (True) := rfl
@[simp] theorem accessAt46 (s : State) : accesses s instructions[46] = [.read (s.sp+144) 8] := rfl
@[simp] theorem allowAt46 (s : State) : allowed s 46 = (s.spAligned = true ∧ s.mem.canRead (address s.sp 144) 8 = true) := rfl
@[simp] theorem accessAt47 (s : State) : accesses s instructions[47] = [.read (s.sp+136) 8] := rfl
@[simp] theorem allowAt47 (s : State) : allowed s 47 = (s.spAligned = true ∧ s.mem.canRead (address s.sp 136) 8 = true) := rfl
@[simp] theorem accessAt48 (s : State) : accesses s instructions[48] = [.read (s.sp+152) 8] := rfl
@[simp] theorem allowAt48 (s : State) : allowed s 48 = (s.spAligned = true ∧ s.mem.canRead (address s.sp 152) 8 = true) := rfl
@[simp] theorem accessAt49 (s : State) : accesses s instructions[49] = [] := rfl
@[simp] theorem allowAt49 (s : State) : allowed s 49 = (True) := rfl
@[simp] theorem accessAt50 (s : State) : accesses s instructions[50] = [] := rfl
@[simp] theorem allowAt50 (s : State) : allowed s 50 = (True) := rfl
@[simp] theorem accessAt51 (s : State) : accesses s instructions[51] = [] := rfl
@[simp] theorem allowAt51 (s : State) : allowed s 51 = (True) := rfl
@[simp] theorem accessAt52 (s : State) : accesses s instructions[52] = [.read ((r64 s .x25)+0) 8] := rfl
@[simp] theorem allowAt52 (s : State) : allowed s 52 = (s.mem.canRead (address (r64 s .x25) 0) 8 = true) := rfl
@[simp] theorem accessAt53 (s : State) : accesses s instructions[53] = [] := rfl
@[simp] theorem allowAt53 (s : State) : allowed s 53 = (True) := rfl
@[simp] theorem accessAt54 (s : State) : accesses s instructions[54] = [] := rfl
@[simp] theorem allowAt54 (s : State) : allowed s 54 = (True) := rfl
@[simp] theorem accessAt55 (s : State) : accesses s instructions[55] = [.read ((r64 s .x25)+8) 8] := rfl
@[simp] theorem allowAt55 (s : State) : allowed s 55 = (s.mem.canRead (address (r64 s .x25) 8) 8 = true) := rfl
@[simp] theorem accessAt56 (s : State) : accesses s instructions[56] = [] := rfl
@[simp] theorem allowAt56 (s : State) : allowed s 56 = (True) := rfl
@[simp] theorem accessAt57 (s : State) : accesses s instructions[57] = [.read ((r64 s .x24)+16) 8] := rfl
@[simp] theorem allowAt57 (s : State) : allowed s 57 = (s.mem.canRead (address (r64 s .x24) 16) 8 = true) := rfl
@[simp] theorem accessAt58 (s : State) : accesses s instructions[58] = [] := rfl
@[simp] theorem allowAt58 (s : State) : allowed s 58 = (True) := rfl
@[simp] theorem accessAt59 (s : State) : accesses s instructions[59] = [] := rfl
@[simp] theorem allowAt59 (s : State) : allowed s 59 = (True) := rfl
@[simp] theorem accessAt60 (s : State) : accesses s instructions[60] = [] := rfl
@[simp] theorem allowAt60 (s : State) : allowed s 60 = (True) := rfl
@[simp] theorem accessAt61 (s : State) : accesses s instructions[61] = [] := rfl
@[simp] theorem allowAt61 (s : State) : allowed s 61 = (True) := rfl
@[simp] theorem accessAt62 (s : State) : accesses s instructions[62] = [.read ((r64 s .x24)+24) 8] := rfl
@[simp] theorem allowAt62 (s : State) : allowed s 62 = (s.mem.canRead (address (r64 s .x24) 24) 8 = true) := rfl
@[simp] theorem accessAt63 (s : State) : accesses s instructions[63] = [] := rfl
@[simp] theorem allowAt63 (s : State) : allowed s 63 = (True) := rfl
@[simp] theorem accessAt64 (s : State) : accesses s instructions[64] = [.read ((r64 s .x24)+8) 8] := rfl
@[simp] theorem allowAt64 (s : State) : allowed s 64 = (s.mem.canRead (address (r64 s .x24) 8) 8 = true) := rfl
@[simp] theorem accessAt65 (s : State) : accesses s instructions[65] = [] := rfl
@[simp] theorem allowAt65 (s : State) : allowed s 65 = (True) := rfl
@[simp] theorem accessAt66 (s : State) : accesses s instructions[66] = [] := rfl
@[simp] theorem allowAt66 (s : State) : allowed s 66 = (True) := rfl
@[simp] theorem accessAt67 (s : State) : accesses s instructions[67] = [.read ((r64 s .x24)+88) 8] := rfl
@[simp] theorem allowAt67 (s : State) : allowed s 67 = (s.mem.canRead (address (r64 s .x24) 88) 8 = true) := rfl
@[simp] theorem accessAt68 (s : State) : accesses s instructions[68] = [] := rfl
@[simp] theorem allowAt68 (s : State) : allowed s 68 = (True) := rfl
@[simp] theorem accessAt69 (s : State) : accesses s instructions[69] = [] := rfl
@[simp] theorem allowAt69 (s : State) : allowed s 69 = (True) := rfl
@[simp] theorem accessAt70 (s : State) : accesses s instructions[70] = [.read ((r64 s .x25)+32) 8] := rfl
@[simp] theorem allowAt70 (s : State) : allowed s 70 = (s.mem.canRead (address (r64 s .x25) 32) 8 = true) := rfl
@[simp] theorem accessAt71 (s : State) : accesses s instructions[71] = [.read ((r64 s .x24)+72) 8] := rfl
@[simp] theorem allowAt71 (s : State) : allowed s 71 = (s.mem.canRead (address (r64 s .x24) 72) 8 = true) := rfl
@[simp] theorem accessAt72 (s : State) : accesses s instructions[72] = [] := rfl
@[simp] theorem allowAt72 (s : State) : allowed s 72 = (True) := rfl
@[simp] theorem accessAt73 (s : State) : accesses s instructions[73] = [] := rfl
@[simp] theorem allowAt73 (s : State) : allowed s 73 = (True) := rfl
@[simp] theorem accessAt74 (s : State) : accesses s instructions[74] = [] := rfl
@[simp] theorem allowAt74 (s : State) : allowed s 74 = (True) := rfl
@[simp] theorem accessAt75 (s : State) : accesses s instructions[75] = [] := rfl
@[simp] theorem allowAt75 (s : State) : allowed s 75 = (True) := rfl
@[simp] theorem accessAt76 (s : State) : accesses s instructions[76] = [.read ((r64 s .x24)+56) 8] := rfl
@[simp] theorem allowAt76 (s : State) : allowed s 76 = (s.mem.canRead (address (r64 s .x24) 56) 8 = true) := rfl
@[simp] theorem accessAt77 (s : State) : accesses s instructions[77] = [] := rfl
@[simp] theorem allowAt77 (s : State) : allowed s 77 = (True) := rfl
@[simp] theorem accessAt78 (s : State) : accesses s instructions[78] = [] := rfl
@[simp] theorem allowAt78 (s : State) : allowed s 78 = (True) := rfl
@[simp] theorem accessAt79 (s : State) : accesses s instructions[79] = [.read ((r64 s .x25)+24) 8] := rfl
@[simp] theorem allowAt79 (s : State) : allowed s 79 = (s.mem.canRead (address (r64 s .x25) 24) 8 = true) := rfl
@[simp] theorem accessAt80 (s : State) : accesses s instructions[80] = [.read ((r64 s .x24)+32) 8] := rfl
@[simp] theorem allowAt80 (s : State) : allowed s 80 = (s.mem.canRead (address (r64 s .x24) 32) 8 = true) := rfl
@[simp] theorem accessAt81 (s : State) : accesses s instructions[81] = [] := rfl
@[simp] theorem allowAt81 (s : State) : allowed s 81 = (True) := rfl
@[simp] theorem accessAt82 (s : State) : accesses s instructions[82] = [] := rfl
@[simp] theorem allowAt82 (s : State) : allowed s 82 = (True) := rfl
@[simp] theorem accessAt83 (s : State) : accesses s instructions[83] = [.read ((r64 s .x25)+40) 8] := rfl
@[simp] theorem allowAt83 (s : State) : allowed s 83 = (s.mem.canRead (address (r64 s .x25) 40) 8 = true) := rfl
@[simp] theorem accessAt84 (s : State) : accesses s instructions[84] = [.read ((r64 s .x24)+104) 8] := rfl
@[simp] theorem allowAt84 (s : State) : allowed s 84 = (s.mem.canRead (address (r64 s .x24) 104) 8 = true) := rfl
@[simp] theorem accessAt85 (s : State) : accesses s instructions[85] = [] := rfl
@[simp] theorem allowAt85 (s : State) : allowed s 85 = (True) := rfl
@[simp] theorem accessAt86 (s : State) : accesses s instructions[86] = [] := rfl
@[simp] theorem allowAt86 (s : State) : allowed s 86 = (True) := rfl
@[simp] theorem accessAt87 (s : State) : accesses s instructions[87] = [.read ((r64 s .x25)+48) 8] := rfl
@[simp] theorem allowAt87 (s : State) : allowed s 87 = (s.mem.canRead (address (r64 s .x25) 48) 8 = true) := rfl
@[simp] theorem accessAt88 (s : State) : accesses s instructions[88] = [] := rfl
@[simp] theorem allowAt88 (s : State) : allowed s 88 = (True) := rfl
@[simp] theorem accessAt89 (s : State) : accesses s instructions[89] = [.read ((r64 s .x24)+120) 8] := rfl
@[simp] theorem allowAt89 (s : State) : allowed s 89 = (s.mem.canRead (address (r64 s .x24) 120) 8 = true) := rfl
@[simp] theorem accessAt90 (s : State) : accesses s instructions[90] = [] := rfl
@[simp] theorem allowAt90 (s : State) : allowed s 90 = (True) := rfl
@[simp] theorem accessAt91 (s : State) : accesses s instructions[91] = [] := rfl
@[simp] theorem allowAt91 (s : State) : allowed s 91 = (True) := rfl
@[simp] theorem accessAt92 (s : State) : accesses s instructions[92] = [.read ((r64 s .x24)+0) 8] := rfl
@[simp] theorem allowAt92 (s : State) : allowed s 92 = (s.mem.canRead (address (r64 s .x24) 0) 8 = true) := rfl
@[simp] theorem accessAt93 (s : State) : accesses s instructions[93] = [] := rfl
@[simp] theorem allowAt93 (s : State) : allowed s 93 = (True) := rfl
@[simp] theorem accessAt94 (s : State) : accesses s instructions[94] = [] := rfl
@[simp] theorem allowAt94 (s : State) : allowed s 94 = (True) := rfl
@[simp] theorem accessAt95 (s : State) : accesses s instructions[95] = [] := rfl
@[simp] theorem allowAt95 (s : State) : allowed s 95 = (True) := rfl
@[simp] theorem accessAt96 (s : State) : accesses s instructions[96] = [] := rfl
@[simp] theorem allowAt96 (s : State) : allowed s 96 = (True) := rfl
@[simp] theorem accessAt97 (s : State) : accesses s instructions[97] = [.read ((r64 s .x27)+1040) 8] := rfl
@[simp] theorem allowAt97 (s : State) : allowed s 97 = (s.mem.canRead (address (r64 s .x27) 1040) 8 = true) := rfl
@[simp] theorem accessAt98 (s : State) : accesses s instructions[98] = [] := rfl
@[simp] theorem allowAt98 (s : State) : allowed s 98 = (True) := rfl
@[simp] theorem accessAt99 (s : State) : accesses s instructions[99] = [] := rfl
@[simp] theorem allowAt99 (s : State) : allowed s 99 = (True) := rfl
@[simp] theorem accessAt100 (s : State) : accesses s instructions[100] = [] := rfl
@[simp] theorem allowAt100 (s : State) : allowed s 100 = (True) := rfl
@[simp] theorem accessAt101 (s : State) : accesses s instructions[101] = [.read ((r64 s .x19)+120) 8] := rfl
@[simp] theorem allowAt101 (s : State) : allowed s 101 = (s.mem.canRead (address (r64 s .x19) 120) 8 = true) := rfl
@[simp] theorem accessAt102 (s : State) : accesses s instructions[102] = [.read ((r64 s .x27)+992) 8] := rfl
@[simp] theorem allowAt102 (s : State) : allowed s 102 = (s.mem.canRead (address (r64 s .x27) 992) 8 = true) := rfl
@[simp] theorem accessAt103 (s : State) : accesses s instructions[103] = [] := rfl
@[simp] theorem allowAt103 (s : State) : allowed s 103 = (True) := rfl
@[simp] theorem accessAt104 (s : State) : accesses s instructions[104] = [] := rfl
@[simp] theorem allowAt104 (s : State) : allowed s 104 = (True) := rfl
@[simp] theorem accessAt105 (s : State) : accesses s instructions[105] = [.write (s.sp+96) 8] := rfl
@[simp] theorem allowAt105 (s : State) : allowed s 105 = (s.spAligned = true ∧ s.mem.canWrite (address s.sp 96) 8 = true) := rfl
@[simp] theorem accessAt106 (s : State) : accesses s instructions[106] = [] := rfl
@[simp] theorem allowAt106 (s : State) : allowed s 106 = (True) := rfl
@[simp] theorem accessAt107 (s : State) : accesses s instructions[107] = [] := rfl
@[simp] theorem allowAt107 (s : State) : allowed s 107 = (True) := rfl
@[simp] theorem accessAt108 (s : State) : accesses s instructions[108] = [] := rfl
@[simp] theorem allowAt108 (s : State) : allowed s 108 = (s.spAligned = true) := rfl
@[simp] theorem accessAt109 (s : State) : accesses s instructions[109] = [] := rfl
@[simp] theorem allowAt109 (s : State) : allowed s 109 = (True) := rfl
@[simp] theorem accessAt110 (s : State) : accesses s instructions[110] = [.read (s.sp+104) 8] := rfl
@[simp] theorem allowAt110 (s : State) : allowed s 110 = (s.spAligned = true ∧ s.mem.canRead (address s.sp 104) 8 = true) := rfl
@[simp] theorem accessAt111 (s : State) : accesses s instructions[111] = [.read (s.sp+96) 8] := rfl
@[simp] theorem allowAt111 (s : State) : allowed s 111 = (s.spAligned = true ∧ s.mem.canRead (address s.sp 96) 8 = true) := rfl
@[simp] theorem accessAt112 (s : State) : accesses s instructions[112] = [.read ((r64 s .x27)+1008) 8] := rfl
@[simp] theorem allowAt112 (s : State) : allowed s 112 = (s.mem.canRead (address (r64 s .x27) 1008) 8 = true) := rfl
@[simp] theorem accessAt113 (s : State) : accesses s instructions[113] = [] := rfl
@[simp] theorem allowAt113 (s : State) : allowed s 113 = (True) := rfl
@[simp] theorem accessAt114 (s : State) : accesses s instructions[114] = [] := rfl
@[simp] theorem allowAt114 (s : State) : allowed s 114 = (True) := rfl
@[simp] theorem accessAt115 (s : State) : accesses s instructions[115] = [] := rfl
@[simp] theorem allowAt115 (s : State) : allowed s 115 = (True) := rfl
@[simp] theorem accessAt116 (s : State) : accesses s instructions[116] = [] := rfl
@[simp] theorem allowAt116 (s : State) : allowed s 116 = (True) := rfl
@[simp] theorem accessAt117 (s : State) : accesses s instructions[117] = [] := rfl
@[simp] theorem allowAt117 (s : State) : allowed s 117 = (True) := rfl
@[simp] theorem accessAt118 (s : State) : accesses s instructions[118] = [.read ((r64 s .x27)+1000) 8] := rfl
@[simp] theorem allowAt118 (s : State) : allowed s 118 = (s.mem.canRead (address (r64 s .x27) 1000) 8 = true) := rfl
@[simp] theorem accessAt119 (s : State) : accesses s instructions[119] = [] := rfl
@[simp] theorem allowAt119 (s : State) : allowed s 119 = (True) := rfl
@[simp] theorem accessAt120 (s : State) : accesses s instructions[120] = [] := rfl
@[simp] theorem allowAt120 (s : State) : allowed s 120 = (True) := rfl
@[simp] theorem accessAt121 (s : State) : accesses s instructions[121] = [.read ((r64 s .x19)+128) 8] := rfl
@[simp] theorem allowAt121 (s : State) : allowed s 121 = (s.mem.canRead (address (r64 s .x19) 128) 8 = true) := rfl
@[simp] theorem accessAt122 (s : State) : accesses s instructions[122] = [.read ((r64 s .x27)+1024) 8] := rfl
@[simp] theorem allowAt122 (s : State) : allowed s 122 = (s.mem.canRead (address (r64 s .x27) 1024) 8 = true) := rfl
@[simp] theorem accessAt123 (s : State) : accesses s instructions[123] = [] := rfl
@[simp] theorem allowAt123 (s : State) : allowed s 123 = (True) := rfl
@[simp] theorem accessAt124 (s : State) : accesses s instructions[124] = [] := rfl
@[simp] theorem allowAt124 (s : State) : allowed s 124 = (True) := rfl
@[simp] theorem accessAt125 (s : State) : accesses s instructions[125] = [] := rfl
@[simp] theorem allowAt125 (s : State) : allowed s 125 = (True) := rfl
@[simp] theorem accessAt126 (s : State) : accesses s instructions[126] = [] := rfl
@[simp] theorem allowAt126 (s : State) : allowed s 126 = (True) := rfl
@[simp] theorem accessAt127 (s : State) : accesses s instructions[127] = [.read ((r64 s .x27)+1016) 8] := rfl
@[simp] theorem allowAt127 (s : State) : allowed s 127 = (s.mem.canRead (address (r64 s .x27) 1016) 8 = true) := rfl
@[simp] theorem accessAt128 (s : State) : accesses s instructions[128] = [] := rfl
@[simp] theorem allowAt128 (s : State) : allowed s 128 = (True) := rfl
@[simp] theorem accessAt129 (s : State) : accesses s instructions[129] = [] := rfl
@[simp] theorem allowAt129 (s : State) : allowed s 129 = (True) := rfl
@[simp] theorem accessAt130 (s : State) : accesses s instructions[130] = [.write ((r64 s .x26)+0) 8] := rfl
@[simp] theorem allowAt130 (s : State) : allowed s 130 = (s.mem.canWrite (address (r64 s .x26) 0) 8 = true) := rfl
@[simp] theorem accessAt131 (s : State) : accesses s instructions[131] = [] := rfl
@[simp] theorem allowAt131 (s : State) : allowed s 131 = (True) := rfl
@[simp] theorem accessAt132 (s : State) : accesses s instructions[132] = [.read (s.sp+80) 8,.read (s.sp+80+8) 8] := rfl
@[simp] theorem allowAt132 (s : State) : allowed s 132 = (s.spAligned = true ∧ s.mem.canRead (address s.sp 80) 8 = true ∧ s.mem.canRead (address s.sp 88) 8 = true) := rfl
@[simp] theorem accessAt133 (s : State) : accesses s instructions[133] = [.read (s.sp+64) 8,.read (s.sp+64+8) 8] := rfl
@[simp] theorem allowAt133 (s : State) : allowed s 133 = (s.spAligned = true ∧ s.mem.canRead (address s.sp 64) 8 = true ∧ s.mem.canRead (address s.sp 72) 8 = true) := rfl
@[simp] theorem accessAt134 (s : State) : accesses s instructions[134] = [.read (s.sp+48) 8,.read (s.sp+48+8) 8] := rfl
@[simp] theorem allowAt134 (s : State) : allowed s 134 = (s.spAligned = true ∧ s.mem.canRead (address s.sp 48) 8 = true ∧ s.mem.canRead (address s.sp 56) 8 = true) := rfl
@[simp] theorem accessAt135 (s : State) : accesses s instructions[135] = [.read (s.sp+32) 8,.read (s.sp+32+8) 8] := rfl
@[simp] theorem allowAt135 (s : State) : allowed s 135 = (s.spAligned = true ∧ s.mem.canRead (address s.sp 32) 8 = true ∧ s.mem.canRead (address s.sp 40) 8 = true) := rfl
@[simp] theorem accessAt136 (s : State) : accesses s instructions[136] = [.read (s.sp+16) 8,.read (s.sp+16+8) 8] := rfl
@[simp] theorem allowAt136 (s : State) : allowed s 136 = (s.spAligned = true ∧ s.mem.canRead (address s.sp 16) 8 = true ∧ s.mem.canRead (address s.sp 24) 8 = true) := rfl
@[simp] theorem accessAt137 (s : State) : accesses s instructions[137] = [.read s.sp 8,.read (s.sp+8) 8] := rfl
@[simp] theorem allowAt137 (s : State) : allowed s 137 = (s.spAligned = true ∧ s.mem.canRead (address s.sp 0) 8 = true ∧ s.mem.canRead (address s.sp 8) 8 = true) := rfl
@[simp] theorem accessAt138 (s : State) : accesses s instructions[138] = [] := rfl
@[simp] theorem allowAt138 (s : State) : allowed s 138 = (True) := rfl

end Libp2p.PeerScore.ARM64
