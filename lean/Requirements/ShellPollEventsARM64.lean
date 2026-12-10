import Models.ShellPollEventsARM64
import Models.VarintLengthARM64

namespace Libp2p.ShellPollEvents.ARM64

open Arm64
open Libp2p.VarintLength.ARM64 (patchState)

def indexWord (s : State) : BitVec 64 := s.mem.read64 (s.readReg64 .x0)

def readAddress (layout : Layout) (s : State) : BitVec 64 :=
  address layout (s.readReg64 .x1) (indexWord s)

def referenceOutput (layout : Layout) (s : State) : BitVec 64 :=
  (reference (s.mem.read16 (readAddress layout s))).2

structure Entry (layout : Layout) (base : BitVec 64) (s : State) : Prop where
  loaded : HasImage layout base s.mem
  running : s.status = .Running
  pc : s.pc = base
  codeExtent : base.toNat + 24 ≤ 2 ^ 64
  arrayBorrow : ArrayBorrow layout (s.readReg64 .x1) (indexWord s) (s.readReg64 .x2)
    (fun a => s.mem.canRead a 1 = true)
  indexReadable : s.mem.canRead (s.readReg64 .x0) 8 = true
  fieldReadable : s.mem.canRead (readAddress layout s) 2 = true
  outputWritable : s.mem.canWrite (s.readReg64 .x2) 8 = true
  indexAligned : (s.readReg64 .x0).toNat % 8 = 0
  outputAligned : (s.readReg64 .x2).toNat % 8 = 0
  indexExtent : (s.readReg64 .x0).toNat + 8 ≤ 2 ^ 64
  outputExtent : (s.readReg64 .x2).toNat + 8 ≤ 2 ^ 64
  indexSeparate : ∀ i j : Fin 8,
    s.readReg64 .x0 + BitVec.ofNat 64 i.val ≠ s.readReg64 .x2 + BitVec.ofNat 64 j.val
  codeSeparate : ∀ i : Fin 8, ∀ j : Fin 24,
    s.readReg64 .x2 + BitVec.ofNat 64 i.val ≠ base + BitVec.ofNat 64 j.val
  stackAligned : s.sp.toNat % 16 = 0
  returnAligned : (s.readReg64 .lr).toNat % 4 = 0
  returnExecutable : s.mem.canExec (s.readReg64 .lr) 4 = true
  returnOutside : ∀ i : Fin 6, s.readReg64 .lr ≠ base + BitVec.ofNat 64 (4 * i.val)

def referenceMemory (layout : Layout) (s : State) : Memory :=
  s.mem.write64 (s.readReg64 .x2) (referenceOutput layout s)

abbrev Access := BitVec 64 × Option (BitVec 64 × Nat)

def observe (s : State) (i : Instr) : Access :=
  (s.pc, match i with
    | .ldr _ width _ _ mode | .str width _ mode => some ((evalAddrMode s mode).1, width.bytes)
    | _ => none)

def accessGranted (s : State) (i : Instr) : Prop :=
  match i with
  | .ldr _ width _ _ mode => s.mem.canRead (evalAddrMode s mode).1 width.bytes = true
  | .str width _ mode => s.mem.canWrite (evalAddrMode s mode).1 width.bytes = true
  | _ => True

def eventAt (base input field output : BitVec 64) (site : Nat) : Access :=
  (base + BitVec.ofNat 64 (4 * site), match site with
    | 0 => some (input, 8)
    | 2 => some (field, 2)
    | 3 => some (output, 8)
    | _ => none)

def path : List Nat := [0, 1, 2, 3, 4, 5]

def callTrace (layout : Layout) (base : BitVec 64) (s : State) : List Access :=
  path.map (eventAt base (s.readReg64 .x0) (readAddress layout s) (s.readReg64 .x2))

inductive ObservedStep (layout : Layout) (p : Program) : State → State → Access → Prop
  | exec {s : State} {i : Instr} (running : s.status = .Running)
      (fetched : p.fetchMem s.mem s.pc = some i) (leaf : i ∈ instructions layout)
      (grant : accessGranted s i) : ObservedStep layout p s (p.evalInst i s) (observe s i)

inductive Retires (layout : Layout) (p : Program) : List Access → State → State → Prop
  | done (s : State) : Retires layout p [] s s
  | next {event trace initial after final} : ObservedStep layout p initial after event →
      Retires layout p trace after final → Retires layout p (event :: trace) initial final

inductive Interleaves (layout : Layout) (p : Program) : List Access → State → State → Prop
  | done (s : State) : Interleaves layout p [] s s
  | cpu {event trace initial after final} : ObservedStep layout p initial after event →
      Interleaves layout p trace after final → Interleaves layout p (event :: trace) initial final
  | peer {trace initial final} (address : BitVec 64) (byte : BitVec 8)
      (code : ∀ event ∈ trace, ∀ i : Fin 4, event.1 + BitVec.ofNat 64 i.val ≠ address)
      (data : ∀ event ∈ trace, ∀ p n, event.2 = some (p, n) →
        ∀ i : Fin n, p + BitVec.ofNat 64 i.val ≠ address) :
      Interleaves layout p trace (patchState initial address byte) final →
      Interleaves layout p trace initial final

end Libp2p.ShellPollEvents.ARM64
