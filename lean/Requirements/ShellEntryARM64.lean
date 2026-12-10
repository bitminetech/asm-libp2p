import Models.ShellEntryARM64
import Reference.ShellEntry
import Models.VarintLengthARM64

namespace Libp2p.ShellEntry.ARM64

open Arm64

def params (s : State) : ShellSize.Params :=
  ⟨s.mem.read64 (s.readReg64 .x0 + 8), s.mem.read64 (s.readReg64 .x0 + 16)⟩

def handle (s : State) : BitVec 64 := s.mem.read64 (s.readReg64 .x1)

def output (s : State) : BitVec 64 := (reference (params s) (handle s)).2

/-- Entry permissions and the independently bounded, caller-owned native extent. -/
structure Entry (base : BitVec 64) (state : State) : Prop where
  loaded : HasImage base state.mem
  running : state.status = .Running
  pc : state.pc = base
  codeExtent : base.toNat + 48 ≤ 2 ^ 64
  contextExtent : (state.readReg64 .x0).toNat +
    ShellSize.contextBytes (params state).capacity.toNat (params state).buffer.toNat ≤ 2 ^ 64
  validLayout : ShellSize.valid (params state)
  capacityReadable : state.mem.canRead (state.readReg64 .x0 + 8) 8 = true
  strideReadable : state.mem.canRead (state.readReg64 .x0 + 24) 8 = true
  entriesReadable : state.mem.canRead (state.readReg64 .x0 + 88) 8 = true
  strideStored : state.mem.read64 (state.readReg64 .x0 + 24) =
    BitVec.ofNat 64 (stride (params state).buffer.toNat)
  entriesStored : state.mem.read64 (state.readReg64 .x0 + 88) =
    BitVec.ofNat 64 (entries (params state).capacity.toNat)
  handleReadable : state.mem.canRead (state.readReg64 .x1) 8 = true
  outputWritable : state.mem.canWrite (state.readReg64 .x2) 8 = true
  contextAligned : (state.readReg64 .x0).toNat % 8 = 0
  handleAligned : (state.readReg64 .x1).toNat % 8 = 0
  outputAligned : (state.readReg64 .x2).toNat % 8 = 0
  handleExtent : (state.readReg64 .x1).toNat + 8 ≤ 2 ^ 64
  outputExtent : (state.readReg64 .x2).toNat + 8 ≤ 2 ^ 64
  contextSeparate : ∀ i < ShellSize.contextBytes (params state).capacity.toNat (params state).buffer.toNat,
    ∀ j : Fin 8, state.readReg64 .x0 + BitVec.ofNat 64 i ≠
      state.readReg64 .x2 + BitVec.ofNat 64 j.val
  handleSeparate : ∀ i j : Fin 8,
    state.readReg64 .x1 + BitVec.ofNat 64 i.val ≠ state.readReg64 .x2 + BitVec.ofNat 64 j.val
  codeSeparate : ∀ i : Fin 8, ∀ j : Fin 48,
    state.readReg64 .x2 + BitVec.ofNat 64 i.val ≠ base + BitVec.ofNat 64 j.val
  stackAligned : state.sp.toNat % 16 = 0
  returnAligned : (state.readReg64 .lr).toNat % 4 = 0
  returnExecutable : state.mem.canExec (state.readReg64 .lr) 4 = true
  returnOutside : ∀ i : Fin words.length,
    state.readReg64 .lr ≠ base + BitVec.ofNat 64 (4 * i.val)

def referenceMemory (s : State) : Memory :=
  s.mem.write64 (s.readReg64 .x2) (output s)

def path (s : State) : List Nat :=
  if index (handle s) < (params s).capacity.toNat then List.range 12
  else [0, 1, 2, 3, 4, 5, 9, 10, 11]

open Libp2p.VarintLength.ARM64 (Access observe accessGranted patchState)

def eventAt (base context input output : BitVec 64) (site : Nat) : Access :=
  (base + BitVec.ofNat 64 (4 * site), match site with
    | 0 => some input
    | 3 => some (context + 8)
    | 6 => some (context + 88)
    | 7 => some (context + 24)
    | 9 => some output
    | _ => none)

def callTrace (base : BitVec 64) (s : State) : List Access :=
  (path s).map (eventAt base (s.readReg64 .x0) (s.readReg64 .x1) (s.readReg64 .x2))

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

end Libp2p.ShellEntry.ARM64
