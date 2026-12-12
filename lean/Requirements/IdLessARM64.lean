import Models.IdLessARM64
import Models.VarintLengthARM64

namespace Libp2p.IdLess.ARM64
open Arm64
open Libp2p.VarintLength.ARM64 (patchState)

abbrev Addr := BitVec 64

def atByte (p : Addr) (index : Nat) : Addr := p + BitVec.ofNat 64 index

def Span (p : Addr) (n : Nat) (a : Addr) : Prop :=
  ∃ i : Fin n, a = atByte p i.val

def Apart (p : Addr) (n : Nat) (q : Addr) (m : Nat) : Prop :=
  ∀ a, Span p n a → ¬ Span q m a

structure Entry (base : Addr) (s : State) (b : Input) : Prop where
  loaded : HasImage base s.mem
  running : s.status = .Running
  pc : s.pc = base
  stackAligned : s.sp.toNat % 16 = 0
  alignment : ∀ r ∈ [Reg.x0, x1, x2, x3, x4], (s.readReg64 r).toNat % 8 = 0
  span : ∀ rn ∈ [(Reg.x0, b.left.length), (x1, 8), (x2, b.right.length), (x3, 8), (x4, 8)],
    (s.readReg64 rn.1).toNat + rn.2 ≤ 2^64
  separate : ∀ rn ∈ [(Reg.x0, b.left.length), (x1, 8), (x2, b.right.length), (x3, 8)],
    Apart (s.readReg64 x4) 8 (s.readReg64 rn.1) rn.2
  codeSeparate : Apart (s.readReg64 x4) 8 base (4 * words.length)
  returnOutside : ∀ i : Fin 21, s.readReg64 .lr ≠ atByte base (4 * i.val)
  leftLengthReadable : s.mem.canRead (s.readReg64 x1) 8 = true
  rightLengthReadable : s.mem.canRead (s.readReg64 x3) 8 = true
  leftLength : s.mem.read64 (s.readReg64 x1) = BitVec.ofNat 64 b.left.length
  rightLength : s.mem.read64 (s.readReg64 x3) = BitVec.ofNat 64 b.right.length
  leftData : ∀ i : Fin b.left.length,
    s.mem.canRead (atByte (s.readReg64 .x0) i.val) 1 = true ∧
    s.mem.read8 (atByte (s.readReg64 .x0) i.val) = b.left[i].toBitVec
  rightData : ∀ i : Fin b.right.length,
    s.mem.canRead (atByte (s.readReg64 x2) i.val) 1 = true ∧
    s.mem.read8 (atByte (s.readReg64 x2) i.val) = b.right[i].toBitVec
  writable : s.mem.canWrite (s.readReg64 x4) 8 = true

def referenceMemory (s : State) (b : Input) : Memory :=
  s.mem.write64 (s.readReg64 x4) (BitVec.ofNat 64 b.result)

abbrev Access := Addr × Option (Bool × Addr × Nat)

def observe (s : State) (i : Instr) : Access :=
  (s.pc, match i with
    | .ldr _ w _ _ mode => some (false, (evalAddrMode s mode).1, w.bytes)
    | .str w _ mode => some (true, (evalAddrMode s mode).1, w.bytes)
    | _ => none)

def accessGranted (s : State) (i : Instr) : Prop :=
  match i with
  | .ldr _ w _ _ mode => s.mem.canRead (evalAddrMode s mode).1 w.bytes = true
  | .str w _ mode => s.mem.canWrite (evalAddrMode s mode).1 w.bytes = true
  | _ => True

def finishSites (less : Bool) : List Nat :=
  if less then [17, 18, 19, 20] else [15, 16, 18, 19, 20]

def loopSites (i : Nat) : List UInt8 → List UInt8 → List (Nat × Nat)
  | x :: xs, y :: ys =>
    if x.toNat < y.toNat then
      ([5, 6, 7, 8, 9] ++ finishSites true).map (·, i)
    else if y.toNat < x.toNat then
      ([5, 6, 7, 8, 9, 10] ++ finishSites false).map (·, i)
    else
      [5, 6, 7, 8, 9, 10, 11, 12].map (·, i) ++ loopSites (i + 1) xs ys
  | [], [] => ([5, 13, 14] ++ finishSites false).map (·, i)
  | [], _ :: _ => ([5, 13, 14] ++ finishSites true).map (·, i)
  | _ :: _, [] => ([5, 13, 14] ++ finishSites false).map (·, i)

def eventAt (base : Addr) (entry : State) (site : Nat × Nat) : Access :=
  (atByte base (4 * site.1), match site.1 with
    | 0 => some (false, entry.readReg64 x1, 8)
    | 1 => some (false, entry.readReg64 x3, 8)
    | 6 => some (false, atByte (entry.readReg64 .x0) site.2, 1)
    | 7 => some (false, atByte (entry.readReg64 x2) site.2, 1)
    | 18 => some (true, entry.readReg64 x4, 8)
    | _ => none)

def callTrace (base : Addr) (s : State) (b : Input) : List Access :=
  ([0, 1, 2, 3, 4].map (·, 0) ++ loopSites 0 b.left b.right).map (eventAt base s)

inductive ObservedStep (program : Program) : State → State → Access → Prop
  | exec {s : State} (i : Instr) (live : s.status = .Running)
      (fetched : program.fetchMem s.mem s.pc = some i) (leaf : i ∈ instructions) (grant : accessGranted s i) :
      ObservedStep program s (program.evalInst i s) (observe s i)

inductive Retires (program : Program) : List Access → State → State → Prop
  | done (s : State) : Retires program [] s s
  | next {event trace s t final} : ObservedStep program s t event → Retires program trace t final →
      Retires program (event :: trace) s final

inductive Interleaves (p : Program) : List Access → State → State → Prop
  | done (s : State) : Interleaves p [] s s
  | cpu {event trace initial after final} : ObservedStep p initial after event →
      Interleaves p trace after final → Interleaves p (event :: trace) initial final
  | peer {trace initial final} (address : Addr) (byte : BitVec 8)
      (code : ∀ event ∈ trace, ∀ i : Fin 4, event.1 + BitVec.ofNat 64 i.val ≠ address)
      (data : ∀ event ∈ trace, ∀ write p n, event.2 = some (write, p, n) →
        ∀ i : Fin n, p + BitVec.ofNat 64 i.val ≠ address) :
      Interleaves p trace (patchState initial address byte) final →
      Interleaves p trace initial final

end Libp2p.IdLess.ARM64
