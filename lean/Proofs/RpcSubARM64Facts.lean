import Proofs.RpcSubARM64Begin

namespace Libp2p.RpcSub.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

variable {c : Call} {s t u : State} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false

@[simp] theorem accessAt0 (s : State) : accesses s instructions[0] = [.write (s.sp+(-16)) 8,.write (s.sp+(-16)+8) 8] := rfl
@[simp] theorem allowAt0 (s : State) : allowed s 0 = (s.spAligned = true ∧ s.mem.canWrite (address (s.sp - 16) 0) 8 = true ∧ s.mem.canWrite (address (s.sp - 16) 8) 8 = true) := rfl
@[simp] theorem accessAt1 (s : State) : accesses s instructions[1] = [] := rfl
@[simp] theorem allowAt1 (s : State) : allowed s 1 = (s.spAligned = true) := rfl
@[simp] theorem accessAt2 (s : State) : accesses s instructions[2] = [] := rfl
@[simp] theorem allowAt2 (s : State) : allowed s 2 = (s.spAligned = true) := rfl
@[simp] theorem accessAt3 (s : State) : accesses s instructions[3] = [.write (s.sp+16) 8] := rfl
@[simp] theorem allowAt3 (s : State) : allowed s 3 = (s.spAligned = true ∧ s.mem.canWrite (address s.sp 16) 8 = true) := rfl
@[simp] theorem accessAt4 (s : State) : accesses s instructions[4] = [.write (s.sp+24) 8] := rfl
@[simp] theorem allowAt4 (s : State) : allowed s 4 = (s.spAligned = true ∧ s.mem.canWrite (address s.sp 24) 8 = true) := rfl
@[simp] theorem accessAt5 (s : State) : accesses s instructions[5] = [.write (s.sp+32) 8] := rfl
@[simp] theorem allowAt5 (s : State) : allowed s 5 = (s.spAligned = true ∧ s.mem.canWrite (address s.sp 32) 8 = true) := rfl
@[simp] theorem accessAt6 (s : State) : accesses s instructions[6] = [.write (s.sp+40) 8] := rfl
@[simp] theorem allowAt6 (s : State) : allowed s 6 = (s.spAligned = true ∧ s.mem.canWrite (address s.sp 40) 8 = true) := rfl
@[simp] theorem accessAt7 (s : State) : accesses s instructions[7] = [.read (s.readReg64 .x1+0) 8] := rfl
@[simp] theorem allowAt7 (s : State) : allowed s 7 = (s.mem.canRead (address (r64 s .x1) 0) 8 = true) := rfl
@[simp] theorem accessAt8 (s : State) : accesses s instructions[8] = [.read (s.readReg64 .x0+1328) 8] := rfl
@[simp] theorem allowAt8 (s : State) : allowed s 8 = (s.mem.canRead (address (r64 s .x0) 1328) 8 = true) := rfl
@[simp] theorem accessAt9 (s : State) : accesses s instructions[9] = [] := rfl
@[simp] theorem allowAt9 (s : State) : allowed s 9 = (True) := rfl
@[simp] theorem accessAt10 (s : State) : accesses s instructions[10] = [] := rfl
@[simp] theorem allowAt10 (s : State) : allowed s 10 = (True) := rfl
@[simp] theorem accessAt11 (s : State) : accesses s instructions[11] = [] := rfl
@[simp] theorem allowAt11 (s : State) : allowed s 11 = (True) := rfl
@[simp] theorem accessAt12 (s : State) : accesses s instructions[12] = [] := rfl
@[simp] theorem allowAt12 (s : State) : allowed s 12 = (True) := rfl
@[simp] theorem accessAt13 (s : State) : accesses s instructions[13] = [] := rfl
@[simp] theorem allowAt13 (s : State) : allowed s 13 = (True) := rfl
@[simp] theorem accessAt14 (s : State) : accesses s instructions[14] = [.read (s.readReg64 .x4+0) 8] := rfl
@[simp] theorem allowAt14 (s : State) : allowed s 14 = (s.mem.canRead (address (r64 s .x4) 0) 8 = true) := rfl
@[simp] theorem accessAt15 (s : State) : accesses s instructions[15] = [] := rfl
@[simp] theorem allowAt15 (s : State) : allowed s 15 = (True) := rfl
@[simp] theorem accessAt16 (s : State) : accesses s instructions[16] = [] := rfl
@[simp] theorem allowAt16 (s : State) : allowed s 16 = (True) := rfl
@[simp] theorem accessAt17 (s : State) : accesses s instructions[17] = [.write (s.sp+48) 8] := rfl
@[simp] theorem allowAt17 (s : State) : allowed s 17 = (s.spAligned = true ∧ s.mem.canWrite (address s.sp 48) 8 = true) := rfl
@[simp] theorem accessAt18 (s : State) : accesses s instructions[18] = [.read (s.readReg64 .x1+8) 8] := rfl
@[simp] theorem allowAt18 (s : State) : allowed s 18 = (s.mem.canRead (address (r64 s .x1) 8) 8 = true) := rfl
@[simp] theorem accessAt19 (s : State) : accesses s instructions[19] = [.write (s.sp+56) 8] := rfl
@[simp] theorem allowAt19 (s : State) : allowed s 19 = (s.spAligned = true ∧ s.mem.canWrite (address s.sp 56) 8 = true) := rfl
@[simp] theorem accessAt20 (s : State) : accesses s instructions[20] = [.read (s.readReg64 .x1+16) 8] := rfl
@[simp] theorem allowAt20 (s : State) : allowed s 20 = (s.mem.canRead (address (r64 s .x1) 16) 8 = true) := rfl
@[simp] theorem accessAt21 (s : State) : accesses s instructions[21] = [.write (s.sp+64) 8] := rfl
@[simp] theorem allowAt21 (s : State) : allowed s 21 = (s.spAligned = true ∧ s.mem.canWrite (address s.sp 64) 8 = true) := rfl
@[simp] theorem accessAt22 (s : State) : accesses s instructions[22] = [] := rfl
@[simp] theorem allowAt22 (s : State) : allowed s 22 = (True) := rfl
@[simp] theorem accessAt23 (s : State) : accesses s instructions[23] = [.write (s.sp+72) 8] := rfl
@[simp] theorem allowAt23 (s : State) : allowed s 23 = (s.spAligned = true ∧ s.mem.canWrite (address s.sp 72) 8 = true) := rfl
@[simp] theorem accessAt24 (s : State) : accesses s instructions[24] = [.write (s.sp+80) 8] := rfl
@[simp] theorem allowAt24 (s : State) : allowed s 24 = (s.spAligned = true ∧ s.mem.canWrite (address s.sp 80) 8 = true) := rfl
@[simp] theorem accessAt25 (s : State) : accesses s instructions[25] = [.write (s.sp+120) 8] := rfl
@[simp] theorem allowAt25 (s : State) : allowed s 25 = (s.spAligned = true ∧ s.mem.canWrite (address s.sp 120) 8 = true) := rfl
@[simp] theorem accessAt26 (s : State) : accesses s instructions[26] = [.write (s.sp+128) 8] := rfl
@[simp] theorem allowAt26 (s : State) : allowed s 26 = (s.spAligned = true ∧ s.mem.canWrite (address s.sp 128) 8 = true) := rfl
@[simp] theorem accessAt27 (s : State) : accesses s instructions[27] = [.read (s.sp+16) 8] := rfl
@[simp] theorem allowAt27 (s : State) : allowed s 27 = (s.spAligned = true ∧ s.mem.canRead (address s.sp 16) 8 = true) := rfl
@[simp] theorem accessAt28 (s : State) : accesses s instructions[28] = [.read (s.sp+56) 8] := rfl
@[simp] theorem allowAt28 (s : State) : allowed s 28 = (s.spAligned = true ∧ s.mem.canRead (address s.sp 56) 8 = true) := rfl
@[simp] theorem accessAt29 (s : State) : accesses s instructions[29] = [] := rfl
@[simp] theorem allowAt29 (s : State) : allowed s 29 = (True) := rfl
@[simp] theorem accessAt30 (s : State) : accesses s instructions[30] = [] := rfl
@[simp] theorem allowAt30 (s : State) : allowed s 30 = (True) := rfl
@[simp] theorem accessAt31 (s : State) : accesses s instructions[31] = [] := rfl
@[simp] theorem allowAt31 (s : State) : allowed s 31 = (True) := rfl
@[simp] theorem accessAt32 (s : State) : accesses s instructions[32] = [.write (s.sp+144) 8] := rfl
@[simp] theorem allowAt32 (s : State) : allowed s 32 = (s.spAligned = true ∧ s.mem.canWrite (address s.sp 144) 8 = true) := rfl
@[simp] theorem accessAt33 (s : State) : accesses s instructions[33] = [.read (s.sp+64) 8] := rfl
@[simp] theorem allowAt33 (s : State) : allowed s 33 = (s.spAligned = true ∧ s.mem.canRead (address s.sp 64) 8 = true) := rfl
@[simp] theorem accessAt34 (s : State) : accesses s instructions[34] = [.write (s.sp+152) 8] := rfl
@[simp] theorem allowAt34 (s : State) : allowed s 34 = (s.spAligned = true ∧ s.mem.canWrite (address s.sp 152) 8 = true) := rfl
@[simp] theorem accessAt35 (s : State) : accesses s instructions[35] = [] := rfl
@[simp] theorem allowAt35 (s : State) : allowed s 35 = (s.spAligned = true) := rfl
@[simp] theorem accessAt36 (s : State) : accesses s instructions[36] = [] := rfl
@[simp] theorem allowAt36 (s : State) : allowed s 36 = (True) := rfl
@[simp] theorem accessAt37 (s : State) : accesses s instructions[37] = [.read (s.sp+144) 8] := rfl
@[simp] theorem allowAt37 (s : State) : allowed s 37 = (s.spAligned = true ∧ s.mem.canRead (address s.sp 144) 8 = true) := rfl
@[simp] theorem accessAt38 (s : State) : accesses s instructions[38] = [] := rfl
@[simp] theorem allowAt38 (s : State) : allowed s 38 = (True) := rfl
@[simp] theorem accessAt39 (s : State) : accesses s instructions[39] = [] := rfl
@[simp] theorem allowAt39 (s : State) : allowed s 39 = (True) := rfl
@[simp] theorem accessAt40 (s : State) : accesses s instructions[40] = [] := rfl
@[simp] theorem allowAt40 (s : State) : allowed s 40 = (True) := rfl
@[simp] theorem accessAt41 (s : State) : accesses s instructions[41] = [] := rfl
@[simp] theorem allowAt41 (s : State) : allowed s 41 = (True) := rfl
@[simp] theorem accessAt42 (s : State) : accesses s instructions[42] = [.read (s.sp+56) 8] := rfl
@[simp] theorem allowAt42 (s : State) : allowed s 42 = (s.spAligned = true ∧ s.mem.canRead (address s.sp 56) 8 = true) := rfl
@[simp] theorem accessAt43 (s : State) : accesses s instructions[43] = [.read (s.sp+64) 8] := rfl
@[simp] theorem allowAt43 (s : State) : allowed s 43 = (s.spAligned = true ∧ s.mem.canRead (address s.sp 64) 8 = true) := rfl
@[simp] theorem accessAt44 (s : State) : accesses s instructions[44] = [.read (s.sp+184) 8] := rfl
@[simp] theorem allowAt44 (s : State) : allowed s 44 = (s.spAligned = true ∧ s.mem.canRead (address s.sp 184) 8 = true) := rfl
@[simp] theorem accessAt45 (s : State) : accesses s instructions[45] = [] := rfl
@[simp] theorem allowAt45 (s : State) : allowed s 45 = (True) := rfl
@[simp] theorem accessAt46 (s : State) : accesses s instructions[46] = [.write (s.sp+64) 8] := rfl
@[simp] theorem allowAt46 (s : State) : allowed s 46 = (s.spAligned = true ∧ s.mem.canWrite (address s.sp 64) 8 = true) := rfl
@[simp] theorem accessAt47 (s : State) : accesses s instructions[47] = [] := rfl
@[simp] theorem allowAt47 (s : State) : allowed s 47 = (True) := rfl
@[simp] theorem accessAt48 (s : State) : accesses s instructions[48] = [.write (s.sp+56) 8] := rfl
@[simp] theorem allowAt48 (s : State) : allowed s 48 = (s.spAligned = true ∧ s.mem.canWrite (address s.sp 56) 8 = true) := rfl
@[simp] theorem accessAt49 (s : State) : accesses s instructions[49] = [.read (s.sp+152) 8] := rfl
@[simp] theorem allowAt49 (s : State) : allowed s 49 = (s.spAligned = true ∧ s.mem.canRead (address s.sp 152) 8 = true) := rfl
@[simp] theorem accessAt50 (s : State) : accesses s instructions[50] = [.read (s.sp+160) 8] := rfl
@[simp] theorem allowAt50 (s : State) : allowed s 50 = (s.spAligned = true ∧ s.mem.canRead (address s.sp 160) 8 = true) := rfl
@[simp] theorem accessAt51 (s : State) : accesses s instructions[51] = [.read (s.sp+168) 8] := rfl
@[simp] theorem allowAt51 (s : State) : allowed s 51 = (s.spAligned = true ∧ s.mem.canRead (address s.sp 168) 8 = true) := rfl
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
@[simp] theorem accessAt57 (s : State) : accesses s instructions[57] = [.write (s.sp+120) 8] := rfl
@[simp] theorem allowAt57 (s : State) : allowed s 57 = (s.spAligned = true ∧ s.mem.canWrite (address s.sp 120) 8 = true) := rfl
@[simp] theorem accessAt58 (s : State) : accesses s instructions[58] = [.read (s.sp+176) 8] := rfl
@[simp] theorem allowAt58 (s : State) : allowed s 58 = (s.spAligned = true ∧ s.mem.canRead (address s.sp 176) 8 = true) := rfl
@[simp] theorem accessAt59 (s : State) : accesses s instructions[59] = [.write (s.sp+128) 8] := rfl
@[simp] theorem allowAt59 (s : State) : allowed s 59 = (s.spAligned = true ∧ s.mem.canWrite (address s.sp 128) 8 = true) := rfl
@[simp] theorem accessAt60 (s : State) : accesses s instructions[60] = [] := rfl
@[simp] theorem allowAt60 (s : State) : allowed s 60 = (True) := rfl
@[simp] theorem accessAt61 (s : State) : accesses s instructions[61] = [] := rfl
@[simp] theorem allowAt61 (s : State) : allowed s 61 = (True) := rfl
@[simp] theorem accessAt62 (s : State) : accesses s instructions[62] = [] := rfl
@[simp] theorem allowAt62 (s : State) : allowed s 62 = (True) := rfl
@[simp] theorem accessAt63 (s : State) : accesses s instructions[63] = [] := rfl
@[simp] theorem allowAt63 (s : State) : allowed s 63 = (True) := rfl
@[simp] theorem accessAt64 (s : State) : accesses s instructions[64] = [] := rfl
@[simp] theorem allowAt64 (s : State) : allowed s 64 = (True) := rfl
@[simp] theorem accessAt65 (s : State) : accesses s instructions[65] = [] := rfl
@[simp] theorem allowAt65 (s : State) : allowed s 65 = (True) := rfl
@[simp] theorem accessAt66 (s : State) : accesses s instructions[66] = [] := rfl
@[simp] theorem allowAt66 (s : State) : allowed s 66 = (True) := rfl
@[simp] theorem accessAt67 (s : State) : accesses s instructions[67] = [] := rfl
@[simp] theorem allowAt67 (s : State) : allowed s 67 = (True) := rfl
@[simp] theorem accessAt68 (s : State) : accesses s instructions[68] = [.write (s.sp+72) 8] := rfl
@[simp] theorem allowAt68 (s : State) : allowed s 68 = (s.spAligned = true ∧ s.mem.canWrite (address s.sp 72) 8 = true) := rfl
@[simp] theorem accessAt69 (s : State) : accesses s instructions[69] = [] := rfl
@[simp] theorem allowAt69 (s : State) : allowed s 69 = (True) := rfl
@[simp] theorem accessAt70 (s : State) : accesses s instructions[70] = [] := rfl
@[simp] theorem allowAt70 (s : State) : allowed s 70 = (True) := rfl
@[simp] theorem accessAt71 (s : State) : accesses s instructions[71] = [] := rfl
@[simp] theorem allowAt71 (s : State) : allowed s 71 = (True) := rfl
@[simp] theorem accessAt72 (s : State) : accesses s instructions[72] = [] := rfl
@[simp] theorem allowAt72 (s : State) : allowed s 72 = (True) := rfl
@[simp] theorem accessAt73 (s : State) : accesses s instructions[73] = [] := rfl
@[simp] theorem allowAt73 (s : State) : allowed s 73 = (True) := rfl
@[simp] theorem accessAt74 (s : State) : accesses s instructions[74] = [] := rfl
@[simp] theorem allowAt74 (s : State) : allowed s 74 = (True) := rfl
@[simp] theorem accessAt75 (s : State) : accesses s instructions[75] = [.write (s.sp+80) 8] := rfl
@[simp] theorem allowAt75 (s : State) : allowed s 75 = (s.spAligned = true ∧ s.mem.canWrite (address s.sp 80) 8 = true) := rfl
@[simp] theorem accessAt76 (s : State) : accesses s instructions[76] = [] := rfl
@[simp] theorem allowAt76 (s : State) : allowed s 76 = (True) := rfl
@[simp] theorem accessAt77 (s : State) : accesses s instructions[77] = [] := rfl
@[simp] theorem allowAt77 (s : State) : allowed s 77 = (True) := rfl
@[simp] theorem accessAt78 (s : State) : accesses s instructions[78] = [] := rfl
@[simp] theorem allowAt78 (s : State) : allowed s 78 = (True) := rfl
@[simp] theorem accessAt79 (s : State) : accesses s instructions[79] = [.read (s.sp+80) 8] := rfl
@[simp] theorem allowAt79 (s : State) : allowed s 79 = (s.spAligned = true ∧ s.mem.canRead (address s.sp 80) 8 = true) := rfl
@[simp] theorem accessAt80 (s : State) : accesses s instructions[80] = [] := rfl
@[simp] theorem allowAt80 (s : State) : allowed s 80 = (True) := rfl
@[simp] theorem accessAt81 (s : State) : accesses s instructions[81] = [.write (s.sp+80) 8] := rfl
@[simp] theorem allowAt81 (s : State) : allowed s 81 = (s.spAligned = true ∧ s.mem.canWrite (address s.sp 80) 8 = true) := rfl
@[simp] theorem accessAt82 (s : State) : accesses s instructions[82] = [] := rfl
@[simp] theorem allowAt82 (s : State) : allowed s 82 = (True) := rfl
@[simp] theorem accessAt83 (s : State) : accesses s instructions[83] = [.read (s.sp+128) 8] := rfl
@[simp] theorem allowAt83 (s : State) : allowed s 83 = (s.spAligned = true ∧ s.mem.canRead (address s.sp 128) 8 = true) := rfl
@[simp] theorem accessAt84 (s : State) : accesses s instructions[84] = [] := rfl
@[simp] theorem allowAt84 (s : State) : allowed s 84 = (True) := rfl
@[simp] theorem accessAt85 (s : State) : accesses s instructions[85] = [] := rfl
@[simp] theorem allowAt85 (s : State) : allowed s 85 = (True) := rfl
@[simp] theorem accessAt86 (s : State) : accesses s instructions[86] = [] := rfl
@[simp] theorem allowAt86 (s : State) : allowed s 86 = (True) := rfl
@[simp] theorem accessAt87 (s : State) : accesses s instructions[87] = [] := rfl
@[simp] theorem allowAt87 (s : State) : allowed s 87 = (True) := rfl
@[simp] theorem accessAt88 (s : State) : accesses s instructions[88] = [.read (s.sp+16) 8] := rfl
@[simp] theorem allowAt88 (s : State) : allowed s 88 = (s.spAligned = true ∧ s.mem.canRead (address s.sp 16) 8 = true) := rfl
@[simp] theorem accessAt89 (s : State) : accesses s instructions[89] = [.read (s.sp+120) 8] := rfl
@[simp] theorem allowAt89 (s : State) : allowed s 89 = (s.spAligned = true ∧ s.mem.canRead (address s.sp 120) 8 = true) := rfl
@[simp] theorem accessAt90 (s : State) : accesses s instructions[90] = [] := rfl
@[simp] theorem allowAt90 (s : State) : allowed s 90 = (True) := rfl
@[simp] theorem accessAt91 (s : State) : accesses s instructions[91] = [] := rfl
@[simp] theorem allowAt91 (s : State) : allowed s 91 = (s.spAligned = true) := rfl
@[simp] theorem accessAt92 (s : State) : accesses s instructions[92] = [.write (s.sp+192) 8] := rfl
@[simp] theorem allowAt92 (s : State) : allowed s 92 = (s.spAligned = true ∧ s.mem.canWrite (address s.sp 192) 8 = true) := rfl
@[simp] theorem accessAt93 (s : State) : accesses s instructions[93] = [.read (s.readReg64 .x4+0) 1] := rfl
@[simp] theorem allowAt93 (s : State) : allowed s 93 = (s.mem.canRead (r64 s .x4) 1 = true) := rfl
@[simp] theorem accessAt94 (s : State) : accesses s instructions[94] = [.write (s.readReg64 .x5+0) 1] := rfl
@[simp] theorem allowAt94 (s : State) : allowed s 94 = (s.mem.canWrite (r64 s .x5) 1 = true) := rfl
@[simp] theorem accessAt95 (s : State) : accesses s instructions[95] = [] := rfl
@[simp] theorem allowAt95 (s : State) : allowed s 95 = (True) := rfl
@[simp] theorem accessAt96 (s : State) : accesses s instructions[96] = [] := rfl
@[simp] theorem allowAt96 (s : State) : allowed s 96 = (True) := rfl
@[simp] theorem accessAt97 (s : State) : accesses s instructions[97] = [] := rfl
@[simp] theorem allowAt97 (s : State) : allowed s 97 = (True) := rfl
@[simp] theorem accessAt98 (s : State) : accesses s instructions[98] = [] := rfl
@[simp] theorem allowAt98 (s : State) : allowed s 98 = (True) := rfl
@[simp] theorem accessAt99 (s : State) : accesses s instructions[99] = [] := rfl
@[simp] theorem allowAt99 (s : State) : allowed s 99 = (True) := rfl
@[simp] theorem accessAt100 (s : State) : accesses s instructions[100] = [] := rfl
@[simp] theorem allowAt100 (s : State) : allowed s 100 = (s.spAligned = true) := rfl
@[simp] theorem accessAt101 (s : State) : accesses s instructions[101] = [] := rfl
@[simp] theorem allowAt101 (s : State) : allowed s 101 = (s.spAligned = true) := rfl
@[simp] theorem accessAt102 (s : State) : accesses s instructions[102] = [] := rfl
@[simp] theorem allowAt102 (s : State) : allowed s 102 = (s.spAligned = true) := rfl
@[simp] theorem accessAt103 (s : State) : accesses s instructions[103] = [] := rfl
@[simp] theorem allowAt103 (s : State) : allowed s 103 = (True) := rfl
@[simp] theorem accessAt104 (s : State) : accesses s instructions[104] = [.read (s.sp+16) 8] := rfl
@[simp] theorem allowAt104 (s : State) : allowed s 104 = (s.spAligned = true ∧ s.mem.canRead (address s.sp 16) 8 = true) := rfl
@[simp] theorem accessAt105 (s : State) : accesses s instructions[105] = [] := rfl
@[simp] theorem allowAt105 (s : State) : allowed s 105 = (s.spAligned = true) := rfl
@[simp] theorem accessAt106 (s : State) : accesses s instructions[106] = [] := rfl
@[simp] theorem allowAt106 (s : State) : allowed s 106 = (s.spAligned = true) := rfl
@[simp] theorem accessAt107 (s : State) : accesses s instructions[107] = [] := rfl
@[simp] theorem allowAt107 (s : State) : allowed s 107 = (True) := rfl
@[simp] theorem accessAt108 (s : State) : accesses s instructions[108] = [.read (s.sp+464) 8] := rfl
@[simp] theorem allowAt108 (s : State) : allowed s 108 = (s.spAligned = true ∧ s.mem.canRead (address s.sp 464) 8 = true) := rfl
@[simp] theorem accessAt109 (s : State) : accesses s instructions[109] = [] := rfl
@[simp] theorem allowAt109 (s : State) : allowed s 109 = (True) := rfl
@[simp] theorem accessAt110 (s : State) : accesses s instructions[110] = [] := rfl
@[simp] theorem allowAt110 (s : State) : allowed s 110 = (True) := rfl
@[simp] theorem accessAt111 (s : State) : accesses s instructions[111] = [.read (s.sp+72) 8] := rfl
@[simp] theorem allowAt111 (s : State) : allowed s 111 = (s.spAligned = true ∧ s.mem.canRead (address s.sp 72) 8 = true) := rfl
@[simp] theorem accessAt112 (s : State) : accesses s instructions[112] = [] := rfl
@[simp] theorem allowAt112 (s : State) : allowed s 112 = (True) := rfl
@[simp] theorem accessAt113 (s : State) : accesses s instructions[113] = [] := rfl
@[simp] theorem allowAt113 (s : State) : allowed s 113 = (True) := rfl
@[simp] theorem accessAt114 (s : State) : accesses s instructions[114] = [.read (s.sp+16) 8] := rfl
@[simp] theorem allowAt114 (s : State) : allowed s 114 = (s.spAligned = true ∧ s.mem.canRead (address s.sp 16) 8 = true) := rfl
@[simp] theorem accessAt115 (s : State) : accesses s instructions[115] = [.read (s.readReg64 .x0+1344) 8] := rfl
@[simp] theorem allowAt115 (s : State) : allowed s 115 = (s.mem.canRead (address (r64 s .x0) 1344) 8 = true) := rfl
@[simp] theorem accessAt116 (s : State) : accesses s instructions[116] = [] := rfl
@[simp] theorem allowAt116 (s : State) : allowed s 116 = (True) := rfl
@[simp] theorem accessAt117 (s : State) : accesses s instructions[117] = [.read (s.readReg64 .x0+1352) 8] := rfl
@[simp] theorem allowAt117 (s : State) : allowed s 117 = (s.mem.canRead (address (r64 s .x0) 1352) 8 = true) := rfl
@[simp] theorem accessAt118 (s : State) : accesses s instructions[118] = [] := rfl
@[simp] theorem allowAt118 (s : State) : allowed s 118 = (True) := rfl
@[simp] theorem accessAt119 (s : State) : accesses s instructions[119] = [] := rfl
@[simp] theorem allowAt119 (s : State) : allowed s 119 = (True) := rfl
@[simp] theorem accessAt120 (s : State) : accesses s instructions[120] = [] := rfl
@[simp] theorem allowAt120 (s : State) : allowed s 120 = (True) := rfl
@[simp] theorem accessAt121 (s : State) : accesses s instructions[121] = [.read (s.readReg64 .x5+0) 8] := rfl
@[simp] theorem allowAt121 (s : State) : allowed s 121 = (s.mem.canRead (address (r64 s .x5) 0) 8 = true) := rfl
@[simp] theorem accessAt122 (s : State) : accesses s instructions[122] = [] := rfl
@[simp] theorem allowAt122 (s : State) : allowed s 122 = (True) := rfl
@[simp] theorem accessAt123 (s : State) : accesses s instructions[123] = [] := rfl
@[simp] theorem allowAt123 (s : State) : allowed s 123 = (True) := rfl
@[simp] theorem accessAt124 (s : State) : accesses s instructions[124] = [] := rfl
@[simp] theorem allowAt124 (s : State) : allowed s 124 = (True) := rfl
@[simp] theorem accessAt125 (s : State) : accesses s instructions[125] = [] := rfl
@[simp] theorem allowAt125 (s : State) : allowed s 125 = (True) := rfl
@[simp] theorem accessAt126 (s : State) : accesses s instructions[126] = [] := rfl
@[simp] theorem allowAt126 (s : State) : allowed s 126 = (True) := rfl
@[simp] theorem accessAt127 (s : State) : accesses s instructions[127] = [] := rfl
@[simp] theorem allowAt127 (s : State) : allowed s 127 = (True) := rfl
@[simp] theorem accessAt128 (s : State) : accesses s instructions[128] = [.read (s.sp+16) 8] := rfl
@[simp] theorem allowAt128 (s : State) : allowed s 128 = (s.spAligned = true ∧ s.mem.canRead (address s.sp 16) 8 = true) := rfl
@[simp] theorem accessAt129 (s : State) : accesses s instructions[129] = [.read (s.sp+24) 8] := rfl
@[simp] theorem allowAt129 (s : State) : allowed s 129 = (s.spAligned = true ∧ s.mem.canRead (address s.sp 24) 8 = true) := rfl
@[simp] theorem accessAt130 (s : State) : accesses s instructions[130] = [.read (s.readReg64 .x1+0) 8] := rfl
@[simp] theorem allowAt130 (s : State) : allowed s 130 = (s.mem.canRead (address (r64 s .x1) 0) 8 = true) := rfl
@[simp] theorem accessAt131 (s : State) : accesses s instructions[131] = [.read (s.readReg64 .x0+1352) 8] := rfl
@[simp] theorem allowAt131 (s : State) : allowed s 131 = (s.mem.canRead (address (r64 s .x0) 1352) 8 = true) := rfl
@[simp] theorem accessAt132 (s : State) : accesses s instructions[132] = [] := rfl
@[simp] theorem allowAt132 (s : State) : allowed s 132 = (True) := rfl
@[simp] theorem accessAt133 (s : State) : accesses s instructions[133] = [] := rfl
@[simp] theorem allowAt133 (s : State) : allowed s 133 = (True) := rfl
@[simp] theorem accessAt134 (s : State) : accesses s instructions[134] = [] := rfl
@[simp] theorem allowAt134 (s : State) : allowed s 134 = (True) := rfl
@[simp] theorem accessAt135 (s : State) : accesses s instructions[135] = [.read (s.readReg64 .x0+1360) 8] := rfl
@[simp] theorem allowAt135 (s : State) : allowed s 135 = (s.mem.canRead (address (r64 s .x0) 1360) 8 = true) := rfl
@[simp] theorem accessAt136 (s : State) : accesses s instructions[136] = [] := rfl
@[simp] theorem allowAt136 (s : State) : allowed s 136 = (True) := rfl
@[simp] theorem accessAt137 (s : State) : accesses s instructions[137] = [] := rfl
@[simp] theorem allowAt137 (s : State) : allowed s 137 = (True) := rfl
@[simp] theorem accessAt138 (s : State) : accesses s instructions[138] = [.write (s.sp+96) 8] := rfl
@[simp] theorem allowAt138 (s : State) : allowed s 138 = (s.spAligned = true ∧ s.mem.canWrite (address s.sp 96) 8 = true) := rfl
@[simp] theorem accessAt139 (s : State) : accesses s instructions[139] = [] := rfl
@[simp] theorem allowAt139 (s : State) : allowed s 139 = (True) := rfl
@[simp] theorem accessAt140 (s : State) : accesses s instructions[140] = [] := rfl
@[simp] theorem allowAt140 (s : State) : allowed s 140 = (True) := rfl
@[simp] theorem accessAt141 (s : State) : accesses s instructions[141] = [.read (s.readReg64 .x0+1344) 8] := rfl
@[simp] theorem allowAt141 (s : State) : allowed s 141 = (s.mem.canRead (address (r64 s .x0) 1344) 8 = true) := rfl
@[simp] theorem accessAt142 (s : State) : accesses s instructions[142] = [] := rfl
@[simp] theorem allowAt142 (s : State) : allowed s 142 = (True) := rfl
@[simp] theorem accessAt143 (s : State) : accesses s instructions[143] = [] := rfl
@[simp] theorem allowAt143 (s : State) : allowed s 143 = (True) := rfl
@[simp] theorem accessAt144 (s : State) : accesses s instructions[144] = [.write (s.sp+104) 8] := rfl
@[simp] theorem allowAt144 (s : State) : allowed s 144 = (s.spAligned = true ∧ s.mem.canWrite (address s.sp 104) 8 = true) := rfl
@[simp] theorem accessAt145 (s : State) : accesses s instructions[145] = [.read (s.readReg64 .x5+0) 8] := rfl
@[simp] theorem allowAt145 (s : State) : allowed s 145 = (s.mem.canRead (address (r64 s .x5) 0) 8 = true) := rfl
@[simp] theorem accessAt146 (s : State) : accesses s instructions[146] = [] := rfl
@[simp] theorem allowAt146 (s : State) : allowed s 146 = (True) := rfl
@[simp] theorem accessAt147 (s : State) : accesses s instructions[147] = [.read (s.sp+72) 8] := rfl
@[simp] theorem allowAt147 (s : State) : allowed s 147 = (s.spAligned = true ∧ s.mem.canRead (address s.sp 72) 8 = true) := rfl
@[simp] theorem accessAt148 (s : State) : accesses s instructions[148] = [] := rfl
@[simp] theorem allowAt148 (s : State) : allowed s 148 = (True) := rfl
@[simp] theorem accessAt149 (s : State) : accesses s instructions[149] = [] := rfl
@[simp] theorem allowAt149 (s : State) : allowed s 149 = (True) := rfl
@[simp] theorem accessAt150 (s : State) : accesses s instructions[150] = [] := rfl
@[simp] theorem allowAt150 (s : State) : allowed s 150 = (True) := rfl
@[simp] theorem accessAt151 (s : State) : accesses s instructions[151] = [] := rfl
@[simp] theorem allowAt151 (s : State) : allowed s 151 = (True) := rfl
@[simp] theorem accessAt152 (s : State) : accesses s instructions[152] = [] := rfl
@[simp] theorem allowAt152 (s : State) : allowed s 152 = (True) := rfl
@[simp] theorem accessAt153 (s : State) : accesses s instructions[153] = [.write (s.sp+56) 8] := rfl
@[simp] theorem allowAt153 (s : State) : allowed s 153 = (s.spAligned = true ∧ s.mem.canWrite (address s.sp 56) 8 = true) := rfl
@[simp] theorem accessAt154 (s : State) : accesses s instructions[154] = [.read (s.sp+32) 8] := rfl
@[simp] theorem allowAt154 (s : State) : allowed s 154 = (s.spAligned = true ∧ s.mem.canRead (address s.sp 32) 8 = true) := rfl
@[simp] theorem accessAt155 (s : State) : accesses s instructions[155] = [] := rfl
@[simp] theorem allowAt155 (s : State) : allowed s 155 = (s.spAligned = true) := rfl
@[simp] theorem accessAt156 (s : State) : accesses s instructions[156] = [] := rfl
@[simp] theorem allowAt156 (s : State) : allowed s 156 = (s.spAligned = true) := rfl
@[simp] theorem accessAt157 (s : State) : accesses s instructions[157] = [] := rfl
@[simp] theorem allowAt157 (s : State) : allowed s 157 = (True) := rfl
@[simp] theorem accessAt158 (s : State) : accesses s instructions[158] = [] := rfl
@[simp] theorem allowAt158 (s : State) : allowed s 158 = (True) := rfl
@[simp] theorem accessAt159 (s : State) : accesses s instructions[159] = [] := rfl
@[simp] theorem allowAt159 (s : State) : allowed s 159 = (True) := rfl
@[simp] theorem accessAt160 (s : State) : accesses s instructions[160] = [.read (s.sp+72) 8] := rfl
@[simp] theorem allowAt160 (s : State) : allowed s 160 = (s.spAligned = true ∧ s.mem.canRead (address s.sp 72) 8 = true) := rfl
@[simp] theorem accessAt161 (s : State) : accesses s instructions[161] = [] := rfl
@[simp] theorem allowAt161 (s : State) : allowed s 161 = (True) := rfl
@[simp] theorem accessAt162 (s : State) : accesses s instructions[162] = [] := rfl
@[simp] theorem allowAt162 (s : State) : allowed s 162 = (True) := rfl
@[simp] theorem accessAt163 (s : State) : accesses s instructions[163] = [.read (s.sp+464) 8] := rfl
@[simp] theorem allowAt163 (s : State) : allowed s 163 = (s.spAligned = true ∧ s.mem.canRead (address s.sp 464) 8 = true) := rfl
@[simp] theorem accessAt164 (s : State) : accesses s instructions[164] = [] := rfl
@[simp] theorem allowAt164 (s : State) : allowed s 164 = (True) := rfl
@[simp] theorem accessAt165 (s : State) : accesses s instructions[165] = [] := rfl
@[simp] theorem allowAt165 (s : State) : allowed s 165 = (True) := rfl
@[simp] theorem accessAt166 (s : State) : accesses s instructions[166] = [.read (s.sp+104) 8] := rfl
@[simp] theorem allowAt166 (s : State) : allowed s 166 = (s.spAligned = true ∧ s.mem.canRead (address s.sp 104) 8 = true) := rfl
@[simp] theorem accessAt167 (s : State) : accesses s instructions[167] = [] := rfl
@[simp] theorem allowAt167 (s : State) : allowed s 167 = (True) := rfl
@[simp] theorem accessAt168 (s : State) : accesses s instructions[168] = [.write (s.readReg64 .x4+0) 8] := rfl
@[simp] theorem allowAt168 (s : State) : allowed s 168 = (s.mem.canWrite (address (r64 s .x4) 0) 8 = true) := rfl
@[simp] theorem accessAt169 (s : State) : accesses s instructions[169] = [] := rfl
@[simp] theorem allowAt169 (s : State) : allowed s 169 = (True) := rfl
@[simp] theorem accessAt170 (s : State) : accesses s instructions[170] = [.write (s.readReg64 .x4+8) 8] := rfl
@[simp] theorem allowAt170 (s : State) : allowed s 170 = (s.mem.canWrite (address (r64 s .x4) 8) 8 = true) := rfl
@[simp] theorem accessAt171 (s : State) : accesses s instructions[171] = [.read (s.sp+128) 8] := rfl
@[simp] theorem allowAt171 (s : State) : allowed s 171 = (s.spAligned = true ∧ s.mem.canRead (address s.sp 128) 8 = true) := rfl
@[simp] theorem accessAt172 (s : State) : accesses s instructions[172] = [.write (s.readReg64 .x4+16) 8] := rfl
@[simp] theorem allowAt172 (s : State) : allowed s 172 = (s.mem.canWrite (address (r64 s .x4) 16) 8 = true) := rfl
@[simp] theorem accessAt173 (s : State) : accesses s instructions[173] = [.read (s.sp+200) 8] := rfl
@[simp] theorem allowAt173 (s : State) : allowed s 173 = (s.spAligned = true ∧ s.mem.canRead (address s.sp 200) 8 = true) := rfl
@[simp] theorem accessAt174 (s : State) : accesses s instructions[174] = [.write (s.readReg64 .x4+24) 8] := rfl
@[simp] theorem allowAt174 (s : State) : allowed s 174 = (s.mem.canWrite (address (r64 s .x4) 24) 8 = true) := rfl
@[simp] theorem accessAt175 (s : State) : accesses s instructions[175] = [] := rfl
@[simp] theorem allowAt175 (s : State) : allowed s 175 = (True) := rfl
@[simp] theorem accessAt176 (s : State) : accesses s instructions[176] = [] := rfl
@[simp] theorem allowAt176 (s : State) : allowed s 176 = (True) := rfl
@[simp] theorem accessAt177 (s : State) : accesses s instructions[177] = [] := rfl
@[simp] theorem allowAt177 (s : State) : allowed s 177 = (True) := rfl
@[simp] theorem accessAt178 (s : State) : accesses s instructions[178] = [.write (s.readReg64 .x5+0) 8] := rfl
@[simp] theorem allowAt178 (s : State) : allowed s 178 = (s.mem.canWrite (address (r64 s .x5) 0) 8 = true) := rfl
@[simp] theorem accessAt179 (s : State) : accesses s instructions[179] = [] := rfl
@[simp] theorem allowAt179 (s : State) : allowed s 179 = (True) := rfl
@[simp] theorem accessAt180 (s : State) : accesses s instructions[180] = [] := rfl
@[simp] theorem allowAt180 (s : State) : allowed s 180 = (True) := rfl
@[simp] theorem accessAt181 (s : State) : accesses s instructions[181] = [] := rfl
@[simp] theorem allowAt181 (s : State) : allowed s 181 = (True) := rfl
@[simp] theorem accessAt182 (s : State) : accesses s instructions[182] = [] := rfl
@[simp] theorem allowAt182 (s : State) : allowed s 182 = (True) := rfl
@[simp] theorem accessAt183 (s : State) : accesses s instructions[183] = [] := rfl
@[simp] theorem allowAt183 (s : State) : allowed s 183 = (True) := rfl
@[simp] theorem accessAt184 (s : State) : accesses s instructions[184] = [] := rfl
@[simp] theorem allowAt184 (s : State) : allowed s 184 = (True) := rfl
@[simp] theorem accessAt185 (s : State) : accesses s instructions[185] = [] := rfl
@[simp] theorem allowAt185 (s : State) : allowed s 185 = (s.spAligned = true) := rfl
@[simp] theorem accessAt186 (s : State) : accesses s instructions[186] = [.read (s.sp+128) 8] := rfl
@[simp] theorem allowAt186 (s : State) : allowed s 186 = (s.spAligned = true ∧ s.mem.canRead (address s.sp 128) 8 = true) := rfl
@[simp] theorem accessAt187 (s : State) : accesses s instructions[187] = [.read (s.readReg64 .x4+0) 1] := rfl
@[simp] theorem allowAt187 (s : State) : allowed s 187 = (s.mem.canRead (r64 s .x4) 1 = true) := rfl
@[simp] theorem accessAt188 (s : State) : accesses s instructions[188] = [.write (s.readReg64 .x5+0) 1] := rfl
@[simp] theorem allowAt188 (s : State) : allowed s 188 = (s.mem.canWrite (r64 s .x5) 1 = true) := rfl
@[simp] theorem accessAt189 (s : State) : accesses s instructions[189] = [] := rfl
@[simp] theorem allowAt189 (s : State) : allowed s 189 = (True) := rfl
@[simp] theorem accessAt190 (s : State) : accesses s instructions[190] = [] := rfl
@[simp] theorem allowAt190 (s : State) : allowed s 190 = (True) := rfl
@[simp] theorem accessAt191 (s : State) : accesses s instructions[191] = [] := rfl
@[simp] theorem allowAt191 (s : State) : allowed s 191 = (True) := rfl
@[simp] theorem accessAt192 (s : State) : accesses s instructions[192] = [] := rfl
@[simp] theorem allowAt192 (s : State) : allowed s 192 = (True) := rfl
@[simp] theorem accessAt193 (s : State) : accesses s instructions[193] = [] := rfl
@[simp] theorem allowAt193 (s : State) : allowed s 193 = (True) := rfl
@[simp] theorem accessAt194 (s : State) : accesses s instructions[194] = [.read (s.sp+104) 8] := rfl
@[simp] theorem allowAt194 (s : State) : allowed s 194 = (s.spAligned = true ∧ s.mem.canRead (address s.sp 104) 8 = true) := rfl
@[simp] theorem accessAt195 (s : State) : accesses s instructions[195] = [.read (s.readReg64 .x4+312) 8] := rfl
@[simp] theorem allowAt195 (s : State) : allowed s 195 = (s.mem.canRead (address (r64 s .x4) 312) 8 = true) := rfl
@[simp] theorem accessAt196 (s : State) : accesses s instructions[196] = [] := rfl
@[simp] theorem allowAt196 (s : State) : allowed s 196 = (True) := rfl
@[simp] theorem accessAt197 (s : State) : accesses s instructions[197] = [.write (s.readReg64 .x4+312) 8] := rfl
@[simp] theorem allowAt197 (s : State) : allowed s 197 = (s.mem.canWrite (address (r64 s .x4) 312) 8 = true) := rfl
@[simp] theorem accessAt198 (s : State) : accesses s instructions[198] = [.read (s.sp+96) 8] := rfl
@[simp] theorem allowAt198 (s : State) : allowed s 198 = (s.spAligned = true ∧ s.mem.canRead (address s.sp 96) 8 = true) := rfl
@[simp] theorem accessAt199 (s : State) : accesses s instructions[199] = [.read (s.readReg64 .x5+0) 8] := rfl
@[simp] theorem allowAt199 (s : State) : allowed s 199 = (s.mem.canRead (address (r64 s .x5) 0) 8 = true) := rfl
@[simp] theorem accessAt200 (s : State) : accesses s instructions[200] = [] := rfl
@[simp] theorem allowAt200 (s : State) : allowed s 200 = (True) := rfl
@[simp] theorem accessAt201 (s : State) : accesses s instructions[201] = [.read (s.sp+80) 8] := rfl
@[simp] theorem allowAt201 (s : State) : allowed s 201 = (s.spAligned = true ∧ s.mem.canRead (address s.sp 80) 8 = true) := rfl
@[simp] theorem accessAt202 (s : State) : accesses s instructions[202] = [] := rfl
@[simp] theorem allowAt202 (s : State) : allowed s 202 = (True) := rfl
@[simp] theorem accessAt203 (s : State) : accesses s instructions[203] = [] := rfl
@[simp] theorem allowAt203 (s : State) : allowed s 203 = (True) := rfl
@[simp] theorem accessAt204 (s : State) : accesses s instructions[204] = [.write (s.readReg64 .x5+0) 8] := rfl
@[simp] theorem allowAt204 (s : State) : allowed s 204 = (s.mem.canWrite (address (r64 s .x5) 0) 8 = true) := rfl
@[simp] theorem accessAt205 (s : State) : accesses s instructions[205] = [] := rfl
@[simp] theorem allowAt205 (s : State) : allowed s 205 = (True) := rfl
@[simp] theorem accessAt206 (s : State) : accesses s instructions[206] = [.read (s.sp+96) 8] := rfl
@[simp] theorem allowAt206 (s : State) : allowed s 206 = (s.spAligned = true ∧ s.mem.canRead (address s.sp 96) 8 = true) := rfl
@[simp] theorem accessAt207 (s : State) : accesses s instructions[207] = [.read (s.readReg64 .x0+0) 8] := rfl
@[simp] theorem allowAt207 (s : State) : allowed s 207 = (s.mem.canRead (address (r64 s .x0) 0) 8 = true) := rfl
@[simp] theorem accessAt208 (s : State) : accesses s instructions[208] = [] := rfl
@[simp] theorem allowAt208 (s : State) : allowed s 208 = (True) := rfl
@[simp] theorem accessAt209 (s : State) : accesses s instructions[209] = [] := rfl
@[simp] theorem allowAt209 (s : State) : allowed s 209 = (True) := rfl
@[simp] theorem accessAt210 (s : State) : accesses s instructions[210] = [] := rfl
@[simp] theorem allowAt210 (s : State) : allowed s 210 = (True) := rfl
@[simp] theorem accessAt211 (s : State) : accesses s instructions[211] = [.read (s.sp+104) 8] := rfl
@[simp] theorem allowAt211 (s : State) : allowed s 211 = (s.spAligned = true ∧ s.mem.canRead (address s.sp 104) 8 = true) := rfl
@[simp] theorem accessAt212 (s : State) : accesses s instructions[212] = [.read (s.sp+40) 8] := rfl
@[simp] theorem allowAt212 (s : State) : allowed s 212 = (s.spAligned = true ∧ s.mem.canRead (address s.sp 40) 8 = true) := rfl
@[simp] theorem accessAt213 (s : State) : accesses s instructions[213] = [.read (s.sp+16) 8] := rfl
@[simp] theorem allowAt213 (s : State) : allowed s 213 = (s.spAligned = true ∧ s.mem.canRead (address s.sp 16) 8 = true) := rfl
@[simp] theorem accessAt214 (s : State) : accesses s instructions[214] = [] := rfl
@[simp] theorem allowAt214 (s : State) : allowed s 214 = (True) := rfl
@[simp] theorem accessAt215 (s : State) : accesses s instructions[215] = [] := rfl
@[simp] theorem allowAt215 (s : State) : allowed s 215 = (True) := rfl
@[simp] theorem accessAt216 (s : State) : accesses s instructions[216] = [.read (s.sp+96) 8] := rfl
@[simp] theorem allowAt216 (s : State) : allowed s 216 = (s.spAligned = true ∧ s.mem.canRead (address s.sp 96) 8 = true) := rfl
@[simp] theorem accessAt217 (s : State) : accesses s instructions[217] = [.read (s.sp+104) 8] := rfl
@[simp] theorem allowAt217 (s : State) : allowed s 217 = (s.spAligned = true ∧ s.mem.canRead (address s.sp 104) 8 = true) := rfl
@[simp] theorem accessAt218 (s : State) : accesses s instructions[218] = [.read (s.readReg64 .x0+0) 8] := rfl
@[simp] theorem allowAt218 (s : State) : allowed s 218 = (s.mem.canRead (address (r64 s .x0) 0) 8 = true) := rfl
@[simp] theorem accessAt219 (s : State) : accesses s instructions[219] = [] := rfl
@[simp] theorem allowAt219 (s : State) : allowed s 219 = (True) := rfl
@[simp] theorem accessAt220 (s : State) : accesses s instructions[220] = [] := rfl
@[simp] theorem allowAt220 (s : State) : allowed s 220 = (True) := rfl
@[simp] theorem accessAt221 (s : State) : accesses s instructions[221] = [] := rfl
@[simp] theorem allowAt221 (s : State) : allowed s 221 = (True) := rfl
@[simp] theorem accessAt222 (s : State) : accesses s instructions[222] = [.read (s.readReg64 .x1+296) 8] := rfl
@[simp] theorem allowAt222 (s : State) : allowed s 222 = (s.mem.canRead (address (r64 s .x1) 296) 8 = true) := rfl
@[simp] theorem accessAt223 (s : State) : accesses s instructions[223] = [] := rfl
@[simp] theorem allowAt223 (s : State) : allowed s 223 = (True) := rfl
@[simp] theorem accessAt224 (s : State) : accesses s instructions[224] = [.write (s.readReg64 .x1+296) 8] := rfl
@[simp] theorem allowAt224 (s : State) : allowed s 224 = (s.mem.canWrite (address (r64 s .x1) 296) 8 = true) := rfl
@[simp] theorem accessAt225 (s : State) : accesses s instructions[225] = [] := rfl
@[simp] theorem allowAt225 (s : State) : allowed s 225 = (True) := rfl
@[simp] theorem accessAt226 (s : State) : accesses s instructions[226] = [.write (s.readReg64 .x0+0) 8] := rfl
@[simp] theorem allowAt226 (s : State) : allowed s 226 = (s.mem.canWrite (address (r64 s .x0) 0) 8 = true) := rfl
@[simp] theorem accessAt227 (s : State) : accesses s instructions[227] = [.read (s.readReg64 .x1+312) 8] := rfl
@[simp] theorem allowAt227 (s : State) : allowed s 227 = (s.mem.canRead (address (r64 s .x1) 312) 8 = true) := rfl
@[simp] theorem accessAt228 (s : State) : accesses s instructions[228] = [] := rfl
@[simp] theorem allowAt228 (s : State) : allowed s 228 = (True) := rfl
@[simp] theorem accessAt229 (s : State) : accesses s instructions[229] = [.write (s.readReg64 .x1+312) 8] := rfl
@[simp] theorem allowAt229 (s : State) : allowed s 229 = (s.mem.canWrite (address (r64 s .x1) 312) 8 = true) := rfl
@[simp] theorem accessAt230 (s : State) : accesses s instructions[230] = [.read (s.readReg64 .x1+8) 8] := rfl
@[simp] theorem allowAt230 (s : State) : allowed s 230 = (s.mem.canRead (address (r64 s .x1) 8) 8 = true) := rfl
@[simp] theorem accessAt231 (s : State) : accesses s instructions[231] = [.read (s.readReg64 .x1+288) 8] := rfl
@[simp] theorem allowAt231 (s : State) : allowed s 231 = (s.mem.canRead (address (r64 s .x1) 288) 8 = true) := rfl
@[simp] theorem accessAt232 (s : State) : accesses s instructions[232] = [] := rfl
@[simp] theorem allowAt232 (s : State) : allowed s 232 = (True) := rfl
@[simp] theorem accessAt233 (s : State) : accesses s instructions[233] = [] := rfl
@[simp] theorem allowAt233 (s : State) : allowed s 233 = (True) := rfl
@[simp] theorem accessAt234 (s : State) : accesses s instructions[234] = [] := rfl
@[simp] theorem allowAt234 (s : State) : allowed s 234 = (True) := rfl
@[simp] theorem accessAt235 (s : State) : accesses s instructions[235] = [] := rfl
@[simp] theorem allowAt235 (s : State) : allowed s 235 = (True) := rfl
@[simp] theorem accessAt236 (s : State) : accesses s instructions[236] = [] := rfl
@[simp] theorem allowAt236 (s : State) : allowed s 236 = (True) := rfl
@[simp] theorem accessAt237 (s : State) : accesses s instructions[237] = [.write (s.readReg64 .x1+0) 8] := rfl
@[simp] theorem allowAt237 (s : State) : allowed s 237 = (s.mem.canWrite (address (r64 s .x1) 0) 8 = true) := rfl
@[simp] theorem accessAt238 (s : State) : accesses s instructions[238] = [] := rfl
@[simp] theorem allowAt238 (s : State) : allowed s 238 = (True) := rfl
@[simp] theorem accessAt239 (s : State) : accesses s instructions[239] = [] := rfl
@[simp] theorem allowAt239 (s : State) : allowed s 239 = (s.spAligned = true) := rfl
@[simp] theorem accessAt240 (s : State) : accesses s instructions[240] = [.read s.sp 8,.read (s.sp+8) 8] := rfl
@[simp] theorem allowAt240 (s : State) : allowed s 240 = (s.spAligned = true ∧ s.mem.canRead (address s.sp 0) 8 = true ∧ s.mem.canRead (address s.sp 8) 8 = true) := rfl
@[simp] theorem accessAt241 (s : State) : accesses s instructions[241] = [] := rfl
@[simp] theorem allowAt241 (s : State) : allowed s 241 = (True) := rfl

end Libp2p.RpcSub.ARM64
