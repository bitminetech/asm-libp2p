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

open Libp2p.VarintLength.ARM64 (Access observe accessGranted patchState)

def eventAt (base input output : BitVec 64) (index : Nat) : Access :=
  (base + BitVec.ofNat 64 (4 * index), match index with
    | 0 => some input
    | 1 => some (input + 8)
    | 20 => some output
    | _ => none)

def callTrace (base : BitVec 64) (s : State) : List Access :=
  (path (params s)).map (eventAt base (s.readReg64 .x0) (s.readReg64 .x1))

inductive ObservedStep (p : Program) : State → State → Access → Prop
  | exec {s : State} {i : Instr} (running : s.status = .Running)
      (fetched : p.fetchMem s.mem s.pc = some i) (leaf : i ∈ instructions)
      (grant : accessGranted s i) : ObservedStep p s (p.evalInst i s) (observe s i)

inductive Retires (p : Program) : List Access → State → State → Prop
  | done (s : State) : Retires p [] s s
  | next {event trace initial after final} : ObservedStep p initial after event →
      Retires p trace after final → Retires p (event :: trace) initial final

inductive Interleaves (p : Program) : List Access → State → State → Prop
  | done (s : State) : Interleaves p [] s s
  | cpu {event trace initial after final} : ObservedStep p initial after event →
      Interleaves p trace after final → Interleaves p (event :: trace) initial final
  | peer {trace initial final} (address : BitVec 64) (byte : BitVec 8)
      (code : ∀ event ∈ trace, ∀ i : Fin 4, event.1 + BitVec.ofNat 64 i.val ≠ address)
      (data : ∀ event ∈ trace, ∀ p, event.2 = some p →
        ∀ i : Fin 8, p + BitVec.ofNat 64 i.val ≠ address) :
      Interleaves p trace (patchState initial address byte) final →
      Interleaves p trace initial final

end Libp2p.ShellSize.ARM64
