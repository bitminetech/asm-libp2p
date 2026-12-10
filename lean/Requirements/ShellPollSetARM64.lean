import Models.ShellPollSetARM64
import Models.VarintLengthARM64

namespace Libp2p.ShellPollSet.ARM64

open Arm64
open Libp2p.VarintLength.ARM64 (patchState)

def indexWord (s : State) : BitVec 64 := s.mem.read64 (s.readReg64 .x2)

def record (layout : Layout) (s : State) : BitVec 64 :=
  baseAddress layout (s.readReg64 .x3) (indexWord s)

def socketValue (layout : Layout) (s : State) : BitVec 64 :=
  match layout with
  | .posix => (s.mem.read32 (s.readReg64 .x0)).setWidth 64
  | .windows => s.mem.read64 (s.readReg64 .x0)

def eventsValue (s : State) : BitVec 16 := s.mem.read16 (s.readReg64 .x1)

def writeSocket (layout : Layout) (m : Memory) (p value : BitVec 64) : Memory :=
  match layout with
  | .posix => m.write32 p (value.setWidth 32)
  | .windows => m.write64 p value

def InBytes (a p : BitVec 64) (n : Nat) : Prop :=
  ∃ i : Fin n, a = p + BitVec.ofNat 64 i.val

def Protected (layout : Layout) (base : BitVec 64) (s : State) (a : BitVec 64) : Prop :=
  InBytes a base 36 ∨ InBytes a (s.readReg64 .x0) 8 ∨
  InBytes a (s.readReg64 .x1) 8 ∨ InBytes a (s.readReg64 .x2) 8 ∨
  InBytes a (record layout s) layout.stride ∨ InBytes a (s.readReg64 .lr) 4

structure Entry (layout : Layout) (base : BitVec 64) (s : State) : Prop where
  loaded : HasImage layout base s.mem
  running : s.status = .Running
  pc : s.pc = base
  codeExtent : base.toNat + 36 ≤ 2 ^ 64
  arrayBorrow : ArrayBorrow layout (s.readReg64 .x3) (indexWord s)
    (fun a => s.mem.canRead a 1 = true)
    (fun a => ¬ InBytes a base 36 ∧ ¬ InBytes a (s.readReg64 .x0) 8 ∧
      ¬ InBytes a (s.readReg64 .x1) 8 ∧ ¬ InBytes a (s.readReg64 .x2) 8 ∧
      ¬ InBytes a (s.readReg64 .lr) 4 ∧ s.mem.canWrite a 1 = true)
  socketReadable : s.mem.canRead (s.readReg64 .x0) 8 = true
  eventsReadable : s.mem.canRead (s.readReg64 .x1) 8 = true
  indexReadable : s.mem.canRead (s.readReg64 .x2) 8 = true
  socketWritable : s.mem.canWrite (record layout s) (socketWidth layout) = true
  eventsWritable : s.mem.canWrite (eventsAddress layout (record layout s)) 2 = true
  reventsWritable : s.mem.canWrite (reventsAddress layout (record layout s)) 2 = true
  inputAligned : ∀ r ∈ [Reg.x0, Reg.x1, Reg.x2], (s.readReg64 r).toNat % 8 = 0
  inputExtent : ∀ r ∈ [Reg.x0, Reg.x1, Reg.x2], (s.readReg64 r).toNat + 8 ≤ 2 ^ 64
  stackAligned : s.sp.toNat % 16 = 0
  returnAligned : (s.readReg64 .lr).toNat % 4 = 0
  returnExecutable : s.mem.canExec (s.readReg64 .lr) 4 = true
  returnOutside : ∀ i : Fin 9, s.readReg64 .lr ≠ base + BitVec.ofNat 64 (4 * i.val)

def socketMemory (layout : Layout) (s : State) : Memory :=
  writeSocket layout s.mem (record layout s) (socketValue layout s)

def eventMemory (layout : Layout) (s : State) : Memory :=
  (socketMemory layout s).write16 (eventsAddress layout (record layout s)) (eventsValue s)

def referenceMemory (layout : Layout) (s : State) : Memory :=
  (eventMemory layout s).write16 (reventsAddress layout (record layout s)) 0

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

def eventAt (layout : Layout) (base socket events index record : BitVec 64) (site : Nat) : Access :=
  (base + BitVec.ofNat 64 (4 * site), match site with
    | 0 => some (index, 8)
    | 2 => some (socket, socketWidth layout)
    | 3 => some (record, socketWidth layout)
    | 4 => some (events, 2)
    | 5 => some (eventsAddress layout record, 2)
    | 6 => some (reventsAddress layout record, 2)
    | _ => none)

def path : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8]

def callTrace (layout : Layout) (base : BitVec 64) (s : State) : List Access :=
  path.map (eventAt layout base (s.readReg64 .x0) (s.readReg64 .x1) (s.readReg64 .x2) (record layout s))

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

end Libp2p.ShellPollSet.ARM64
