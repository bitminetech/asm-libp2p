import Proofs.MuxErrorARM64Begin

namespace Libp2p.MuxError.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

variable {c : Call} {s t u : State} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false

@[simp] theorem accessAt0 (s : State) : accesses s instructions[0] = [.write (s.sp+(-32)) 8,.write (s.sp+(-32)+8) 8] := rfl
@[simp] theorem allowAt0 (s : State) : allowed s 0 = (s.spAligned = true ∧ s.mem.canWrite (address (s.sp - 32) 0) 8 = true ∧ s.mem.canWrite (address (s.sp - 32) 8) 8 = true) := rfl
@[simp] theorem accessAt1 (s : State) : accesses s instructions[1] = [] := rfl
@[simp] theorem allowAt1 (s : State) : allowed s 1 = (s.spAligned = true) := rfl
@[simp] theorem accessAt2 (s : State) : accesses s instructions[2] = [.read (s.readReg64 .x1+0) 8] := rfl
@[simp] theorem allowAt2 (s : State) : allowed s 2 = (s.mem.canRead (address (r64 s .x1) 0) 8 = true) := rfl
@[simp] theorem accessAt3 (s : State) : accesses s instructions[3] = [] := rfl
@[simp] theorem allowAt3 (s : State) : allowed s 3 = (True) := rfl
@[simp] theorem accessAt4 (s : State) : accesses s instructions[4] = [.write (s.sp+16) 8] := rfl
@[simp] theorem allowAt4 (s : State) : allowed s 4 = (s.spAligned = true ∧ s.mem.canWrite (address s.sp 16) 8 = true) := rfl
@[simp] theorem accessAt5 (s : State) : accesses s instructions[5] = [.write (s.sp+24) 8] := rfl
@[simp] theorem allowAt5 (s : State) : allowed s 5 = (s.spAligned = true ∧ s.mem.canWrite (address s.sp 24) 8 = true) := rfl
@[simp] theorem accessAt6 (s : State) : accesses s instructions[6] = [] := rfl
@[simp] theorem allowAt6 (s : State) : allowed s 6 = (s.spAligned = true) := rfl
@[simp] theorem accessAt7 (s : State) : accesses s instructions[7] = [] := rfl
@[simp] theorem allowAt7 (s : State) : allowed s 7 = (True) := rfl
@[simp] theorem accessAt8 (s : State) : accesses s instructions[8] = [] := rfl
@[simp] theorem allowAt8 (s : State) : allowed s 8 = (True) := rfl
@[simp] theorem accessAt9 (s : State) : accesses s instructions[9] = [.read s.sp 8,.read (s.sp+8) 8] := rfl
@[simp] theorem allowAt9 (s : State) : allowed s 9 = (s.spAligned = true ∧ s.mem.canRead (address s.sp 0) 8 = true ∧ s.mem.canRead (address s.sp 8) 8 = true) := rfl
@[simp] theorem accessAt10 (s : State) : accesses s instructions[10] = [] := rfl
@[simp] theorem allowAt10 (s : State) : allowed s 10 = (True) := rfl

end Libp2p.MuxError.ARM64
