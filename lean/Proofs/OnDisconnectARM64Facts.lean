import Proofs.OnDisconnectARM64Begin

namespace Libp2p.OnDisconnect.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

variable {c : Call} {s t u : State} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false

@[simp] theorem accessAt0 (s : State) : accesses s instructions[0] = [.write (s.sp+(-96)) 8,.write (s.sp+(-96)+8) 8] := rfl
@[simp] theorem allowAt0 (s : State) : allowed s 0 = (s.spAligned = true ∧ s.mem.canWrite (address (s.sp - 96) 0) 8 = true ∧ s.mem.canWrite (address (s.sp - 96) 8) 8 = true) := rfl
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
@[simp] theorem accessAt6 (s : State) : accesses s instructions[6] = [] := rfl
@[simp] theorem allowAt6 (s : State) : allowed s 6 = (s.spAligned = true) := rfl
@[simp] theorem accessAt7 (s : State) : accesses s instructions[7] = [] := rfl
@[simp] theorem allowAt7 (s : State) : allowed s 7 = (True) := rfl
@[simp] theorem accessAt8 (s : State) : accesses s instructions[8] = [.read (s.sp+48) 8] := rfl
@[simp] theorem allowAt8 (s : State) : allowed s 8 = (s.spAligned = true ∧ s.mem.canRead (address s.sp 48) 8 = true) := rfl
@[simp] theorem accessAt9 (s : State) : accesses s instructions[9] = [] := rfl
@[simp] theorem allowAt9 (s : State) : allowed s 9 = (True) := rfl
@[simp] theorem accessAt10 (s : State) : accesses s instructions[10] = [] := rfl
@[simp] theorem allowAt10 (s : State) : allowed s 10 = (True) := rfl
@[simp] theorem accessAt11 (s : State) : accesses s instructions[11] = [.read (s.sp+16) 8] := rfl
@[simp] theorem allowAt11 (s : State) : allowed s 11 = (s.spAligned = true ∧ s.mem.canRead (address s.sp 16) 8 = true) := rfl
@[simp] theorem accessAt12 (s : State) : accesses s instructions[12] = [] := rfl
@[simp] theorem allowAt12 (s : State) : allowed s 12 = (True) := rfl
@[simp] theorem accessAt13 (s : State) : accesses s instructions[13] = [.read (s.readReg64 .x4+8) 8] := rfl
@[simp] theorem allowAt13 (s : State) : allowed s 13 = (s.mem.canRead (address (r64 s .x4) 8) 8 = true) := rfl
@[simp] theorem accessAt14 (s : State) : accesses s instructions[14] = [] := rfl
@[simp] theorem allowAt14 (s : State) : allowed s 14 = (True) := rfl
@[simp] theorem accessAt15 (s : State) : accesses s instructions[15] = [] := rfl
@[simp] theorem allowAt15 (s : State) : allowed s 15 = (True) := rfl
@[simp] theorem accessAt16 (s : State) : accesses s instructions[16] = [.read (s.readReg64 .x0+1296) 8] := rfl
@[simp] theorem allowAt16 (s : State) : allowed s 16 = (s.mem.canRead (address (r64 s .x0) 1296) 8 = true) := rfl
@[simp] theorem accessAt17 (s : State) : accesses s instructions[17] = [] := rfl
@[simp] theorem allowAt17 (s : State) : allowed s 17 = (True) := rfl
@[simp] theorem accessAt18 (s : State) : accesses s instructions[18] = [.write (s.sp+72) 8] := rfl
@[simp] theorem allowAt18 (s : State) : allowed s 18 = (s.spAligned = true ∧ s.mem.canWrite (address s.sp 72) 8 = true) := rfl
@[simp] theorem accessAt19 (s : State) : accesses s instructions[19] = [.read (s.sp+56) 8] := rfl
@[simp] theorem allowAt19 (s : State) : allowed s 19 = (s.spAligned = true ∧ s.mem.canRead (address s.sp 56) 8 = true) := rfl
@[simp] theorem accessAt20 (s : State) : accesses s instructions[20] = [.read (s.readReg64 .x1+0) 8] := rfl
@[simp] theorem allowAt20 (s : State) : allowed s 20 = (s.mem.canRead (address (r64 s .x1) 0) 8 = true) := rfl
@[simp] theorem accessAt21 (s : State) : accesses s instructions[21] = [] := rfl
@[simp] theorem allowAt21 (s : State) : allowed s 21 = (True) := rfl
@[simp] theorem accessAt22 (s : State) : accesses s instructions[22] = [] := rfl
@[simp] theorem allowAt22 (s : State) : allowed s 22 = (True) := rfl
@[simp] theorem accessAt23 (s : State) : accesses s instructions[23] = [.write (s.sp+64) 8] := rfl
@[simp] theorem allowAt23 (s : State) : allowed s 23 = (s.spAligned = true ∧ s.mem.canWrite (address s.sp 64) 8 = true) := rfl
@[simp] theorem accessAt24 (s : State) : accesses s instructions[24] = [] := rfl
@[simp] theorem allowAt24 (s : State) : allowed s 24 = (True) := rfl
@[simp] theorem accessAt25 (s : State) : accesses s instructions[25] = [.write (s.sp+40) 8] := rfl
@[simp] theorem allowAt25 (s : State) : allowed s 25 = (s.spAligned = true ∧ s.mem.canWrite (address s.sp 40) 8 = true) := rfl
@[simp] theorem accessAt26 (s : State) : accesses s instructions[26] = [.read (s.sp+16) 8] := rfl
@[simp] theorem allowAt26 (s : State) : allowed s 26 = (s.spAligned = true ∧ s.mem.canRead (address s.sp 16) 8 = true) := rfl
@[simp] theorem accessAt27 (s : State) : accesses s instructions[27] = [] := rfl
@[simp] theorem allowAt27 (s : State) : allowed s 27 = (s.spAligned = true) := rfl
@[simp] theorem accessAt28 (s : State) : accesses s instructions[28] = [] := rfl
@[simp] theorem allowAt28 (s : State) : allowed s 28 = (s.spAligned = true) := rfl
@[simp] theorem accessAt29 (s : State) : accesses s instructions[29] = [] := rfl
@[simp] theorem allowAt29 (s : State) : allowed s 29 = (True) := rfl
@[simp] theorem accessAt30 (s : State) : accesses s instructions[30] = [.read (s.sp+80) 8] := rfl
@[simp] theorem allowAt30 (s : State) : allowed s 30 = (s.spAligned = true ∧ s.mem.canRead (address s.sp 80) 8 = true) := rfl
@[simp] theorem accessAt31 (s : State) : accesses s instructions[31] = [] := rfl
@[simp] theorem allowAt31 (s : State) : allowed s 31 = (True) := rfl
@[simp] theorem accessAt32 (s : State) : accesses s instructions[32] = [] := rfl
@[simp] theorem allowAt32 (s : State) : allowed s 32 = (True) := rfl
@[simp] theorem accessAt33 (s : State) : accesses s instructions[33] = [.read (s.sp+72) 8] := rfl
@[simp] theorem allowAt33 (s : State) : allowed s 33 = (s.spAligned = true ∧ s.mem.canRead (address s.sp 72) 8 = true) := rfl
@[simp] theorem accessAt34 (s : State) : accesses s instructions[34] = [.write (s.sp+48) 8] := rfl
@[simp] theorem allowAt34 (s : State) : allowed s 34 = (s.spAligned = true ∧ s.mem.canWrite (address s.sp 48) 8 = true) := rfl
@[simp] theorem accessAt35 (s : State) : accesses s instructions[35] = [.read (s.sp+16) 8] := rfl
@[simp] theorem allowAt35 (s : State) : allowed s 35 = (s.spAligned = true ∧ s.mem.canRead (address s.sp 16) 8 = true) := rfl
@[simp] theorem accessAt36 (s : State) : accesses s instructions[36] = [] := rfl
@[simp] theorem allowAt36 (s : State) : allowed s 36 = (s.spAligned = true) := rfl
@[simp] theorem accessAt37 (s : State) : accesses s instructions[37] = [.read (s.sp+24) 8] := rfl
@[simp] theorem allowAt37 (s : State) : allowed s 37 = (s.spAligned = true ∧ s.mem.canRead (address s.sp 24) 8 = true) := rfl
@[simp] theorem accessAt38 (s : State) : accesses s instructions[38] = [.read (s.sp+32) 8] := rfl
@[simp] theorem allowAt38 (s : State) : allowed s 38 = (s.spAligned = true ∧ s.mem.canRead (address s.sp 32) 8 = true) := rfl
@[simp] theorem accessAt39 (s : State) : accesses s instructions[39] = [] := rfl
@[simp] theorem allowAt39 (s : State) : allowed s 39 = (True) := rfl
@[simp] theorem accessAt40 (s : State) : accesses s instructions[40] = [.read (s.sp+80) 8] := rfl
@[simp] theorem allowAt40 (s : State) : allowed s 40 = (s.spAligned = true ∧ s.mem.canRead (address s.sp 80) 8 = true) := rfl
@[simp] theorem accessAt41 (s : State) : accesses s instructions[41] = [] := rfl
@[simp] theorem allowAt41 (s : State) : allowed s 41 = (True) := rfl
@[simp] theorem accessAt42 (s : State) : accesses s instructions[42] = [] := rfl
@[simp] theorem allowAt42 (s : State) : allowed s 42 = (True) := rfl
@[simp] theorem accessAt43 (s : State) : accesses s instructions[43] = [] := rfl
@[simp] theorem allowAt43 (s : State) : allowed s 43 = (True) := rfl
@[simp] theorem accessAt44 (s : State) : accesses s instructions[44] = [.read s.sp 8,.read (s.sp+8) 8] := rfl
@[simp] theorem allowAt44 (s : State) : allowed s 44 = (s.spAligned = true ∧ s.mem.canRead (address s.sp 0) 8 = true ∧ s.mem.canRead (address s.sp 8) 8 = true) := rfl
@[simp] theorem accessAt45 (s : State) : accesses s instructions[45] = [] := rfl
@[simp] theorem allowAt45 (s : State) : allowed s 45 = (True) := rfl

end Libp2p.OnDisconnect.ARM64
