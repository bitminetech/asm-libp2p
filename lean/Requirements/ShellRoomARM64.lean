import Models.ShellRoomARM64
import Models.VarintLengthARM64

namespace Libp2p.ShellRoom.ARM64

open Arm64
open Libp2p.VarintLength.ARM64 (patchState)

def header (s : State) : Header :=
  let p := s.readReg64 .x0
  ⟨s.mem.read64 p, s.mem.read64 (p + 8), s.mem.read64 (p + 16)⟩

def referenceMemory (s : State) : Memory :=
  s.mem.write64 (s.readReg64 .x1) (reference (header s))

def Protected (base : BitVec 64) (s : State) (address : BitVec 64) : Prop :=
  InBytes address base 40 ∨ InBytes address (s.readReg64 .x0) 24 ∨
    InBytes address (s.readReg64 .x1) 8 ∨ InBytes address (s.readReg64 .lr) 4

structure Entry (base : BitVec 64) (s : State) : Prop where
  loaded : HasImage base s.mem
  running : s.status = .Running
  pc : s.pc = base
  codeExtent : base.toNat + 40 ≤ 2 ^ 64
  sizeReadable : s.mem.canRead (s.readReg64 .x0) 8 = true
  offsetReadable : s.mem.canRead (s.readReg64 .x0 + 8) 8 = true
  countReadable : s.mem.canRead (s.readReg64 .x0 + 16) 8 = true
  outputWritable : s.mem.canWrite (s.readReg64 .x1) 8 = true
  headerAligned : (s.readReg64 .x0).toNat % 8 = 0
  outputAligned : (s.readReg64 .x1).toNat % 8 = 0
  headerExtent : (s.readReg64 .x0).toNat + 24 ≤ 2 ^ 64
  outputExtent : (s.readReg64 .x1).toNat + 8 ≤ 2 ^ 64
  headerSeparate : ∀ i : Fin 24, ∀ k : Fin 8,
    s.readReg64 .x0 + BitVec.ofNat 64 i.val ≠ s.readReg64 .x1 + BitVec.ofNat 64 k.val
  codeSeparate : ∀ i : Fin 8, ∀ j : Fin 40,
    s.readReg64 .x1 + BitVec.ofNat 64 i.val ≠ base + BitVec.ofNat 64 j.val
  stackAligned : s.sp.toNat % 16 = 0
  returnAligned : (s.readReg64 .lr).toNat % 4 = 0
  returnExecutable : s.mem.canExec (s.readReg64 .lr) 4 = true
  returnSeparate : ∀ i : Fin 8, ∀ j : Fin 4,
    s.readReg64 .x1 + BitVec.ofNat 64 i.val ≠ s.readReg64 .lr + BitVec.ofNat 64 j.val
  returnOutside : ∀ i : Fin 10, s.readReg64 .lr ≠ base + BitVec.ofNat 64 (4 * i.val)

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

def eventAt (base input output : BitVec 64) (site : Nat) : Access :=
  (base + BitVec.ofNat 64 (4 * site), match site with
    | 0 => some (input, 8)
    | 1 => some (input + 8, 8)
    | 2 => some (input + 16, 8)
    | 7 => some (output, 8)
    | _ => none)

def path : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]

def callTrace (base : BitVec 64) (s : State) : List Access :=
  path.map (eventAt base (s.readReg64 .x0) (s.readReg64 .x1))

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

end Libp2p.ShellRoom.ARM64
