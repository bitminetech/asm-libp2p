import Models.ActionShrinkARM64
import Models.VarintLengthARM64

namespace Libp2p.ActionShrink.ARM64

open Arm64
open Libp2p.VarintLength.ARM64 (patchState)

def fields (s : State) : Fields :=
  ⟨s.mem.read64 (s.readReg64 .x0), s.mem.read64 (s.readReg64 .x1),
   s.mem.read64 (s.readReg64 .x2)⟩

def sizeMemory (s : State) : Memory :=
  s.mem.write64 (s.readReg64 .x1) (reference (fields s)).size

def referenceMemory (s : State) : Memory :=
  (sizeMemory s).write64 (s.readReg64 .x2) (reference (fields s)).count

def StateByte (s : State) (a : BitVec 64) : Prop :=
  InBytes a (s.readReg64 .x1) 8 ∨ InBytes a (s.readReg64 .x2) 8

def Protected (base : BitVec 64) (s : State) (address : BitVec 64) : Prop :=
  InBytes address base 36 ∨ InBytes address (s.readReg64 .x0) 8 ∨
    StateByte s address ∨ InBytes address (s.readReg64 .lr) 4

structure Entry (base : BitVec 64) (s : State) : Prop where
  loaded : HasImage base s.mem
  running : s.status = .Running
  pc : s.pc = base
  codeExtent : base.toNat + 36 ≤ 2 ^ 64
  requestReadable : s.mem.canRead (s.readReg64 .x0) 8 = true
  sizeReadable : s.mem.canRead (s.readReg64 .x1) 8 = true
  countReadable : s.mem.canRead (s.readReg64 .x2) 8 = true
  sizeWritable : s.mem.canWrite (s.readReg64 .x1) 8 = true
  countWritable : s.mem.canWrite (s.readReg64 .x2) 8 = true
  requestAligned : (s.readReg64 .x0).toNat % 8 = 0
  actionAligned : (s.readReg64 .x1).toNat % 8 = 0
  countAligned : (s.readReg64 .x2).toNat % 8 = 0
  requestExtent : (s.readReg64 .x0).toNat + 8 ≤ 2 ^ 64
  actionExtent : (s.readReg64 .x1).toNat + 8 ≤ 2 ^ 64
  countExtent : (s.readReg64 .x2).toNat + 8 ≤ 2 ^ 64
  placement : ListPlacement (fields s) (s.readReg64 .x1) (s.readReg64 .x2)
  stateSeparate : ∀ a, InBytes a (s.readReg64 .x1) 8 → ¬ InBytes a (s.readReg64 .x2) 8
  stateOwned : ∀ a, StateByte s a →
    ¬ InBytes a base 36 ∧ ¬ InBytes a (s.readReg64 .x0) 8 ∧ ¬ InBytes a (s.readReg64 .lr) 4
  stackAligned : s.sp.toNat % 16 = 0
  returnAligned : (s.readReg64 .lr).toNat % 4 = 0
  returnExecutable : s.mem.canExec (s.readReg64 .lr) 4 = true
  returnOutside : ∀ i : Fin 9, s.readReg64 .lr ≠ base + BitVec.ofNat 64 (4 * i.val)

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

def eventAt (base request action count : BitVec 64) (site : Nat) : Access :=
  (base + BitVec.ofNat 64 (4 * site), match site with
    | 0 => some (request, 8)
    | 1 | 5 => some (action, 8)
    | 2 | 6 => some (count, 8)
    | _ => none)

def path : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8]

def callTrace (base : BitVec 64) (s : State) : List Access :=
  path.map (eventAt base (s.readReg64 .x0) (s.readReg64 .x1) (s.readReg64 .x2))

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
      (data : ∀ event ∈ trace, ∀ p n, event.2 = some (p, n) →
        ∀ i : Fin n, p + BitVec.ofNat 64 i.val ≠ address) :
      Interleaves p trace (patchState initial address byte) final →
      Interleaves p trace initial final

end Libp2p.ActionShrink.ARM64
