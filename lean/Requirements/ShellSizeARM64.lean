import Models.ShellSizeARM64
import Reference.ShellSize
import Models.VarintLengthARM64

namespace Libp2p.ShellSize.ARM64

open Arm64

/-- Caller and loader assumptions for the actual callable shell-size leaf. -/
structure Entry (base : BitVec 64) (state : State) : Prop where
  loaded : HasImage base state.mem
  running : state.status = .Running
  pc : state.pc = base
  codeExtent : base.toNat + 100 ≤ 2 ^ 64
  capacityReadable : state.mem.canRead (state.readReg64 .x0) 8 = true
  bufferReadable : state.mem.canRead (state.readReg64 .x0 + 8) 8 = true
  outputWritable : state.mem.canWrite (state.readReg64 .x1) 8 = true
  inputAligned : (state.readReg64 .x0).toNat % 8 = 0
  outputAligned : (state.readReg64 .x1).toNat % 8 = 0
  inputExtent : (state.readReg64 .x0).toNat + 16 ≤ 2 ^ 64
  outputExtent : (state.readReg64 .x1).toNat + 8 ≤ 2 ^ 64
  inputSeparate : ∀ i : Fin 16, ∀ j : Fin 8,
    state.readReg64 .x0 + BitVec.ofNat 64 i.val ≠ state.readReg64 .x1 + BitVec.ofNat 64 j.val
  codeSeparate : ∀ i : Fin 8, ∀ j : Fin 100,
    state.readReg64 .x1 + BitVec.ofNat 64 i.val ≠ base + BitVec.ofNat 64 j.val
  stackAligned : state.sp.toNat % 16 = 0
  returnAligned : (state.readReg64 .lr).toNat % 4 = 0
  returnExecutable : state.mem.canExec (state.readReg64 .lr) 4 = true
  returnOutside : ∀ i : Fin words.length,
    state.readReg64 .lr ≠ base + BitVec.ofNat 64 (4 * i.val)

def params (s : State) : Params :=
  ⟨s.mem.read64 (s.readReg64 .x0), s.mem.read64 (s.readReg64 .x0 + 8)⟩

def referenceMemory (s : State) : Memory :=
  match reference (params s) with
  | .ok size => s.mem.write64 (s.readReg64 .x1) (BitVec.ofNat 64 size)
  | .invalidConfig => s.mem

def path (p : Params) : List Nat :=
  if p.capacity = 0#64 then [0, 1, 2, 23, 24]
  else if 65536 < p.capacity.toNat then [0, 1, 2, 3, 4, 5, 23, 24]
  else if p.buffer.toNat < 4096 then [0, 1, 2, 3, 4, 5, 6, 7, 8, 23, 24]
  else if 1073741824 < p.buffer.toNat then List.range 12 ++ [23, 24]
  else List.range 23

end Libp2p.ShellSize.ARM64
