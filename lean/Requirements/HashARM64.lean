import Models.HashARM64
import Models.VarintLengthARM64

namespace Libp2p.Hash.ARM64
open Arm64
open Libp2p.VarintLength.ARM64 (patchState)

abbrev Addr := BitVec 64

def atByte (p : Addr) (index : Nat) : Addr := p + BitVec.ofNat 64 index

def Span (p : Addr) (n : Nat) (a : Addr) : Prop :=
  ∃ i : Fin n, a = atByte p i.val

def Apart (p : Addr) (n : Nat) (q : Addr) (m : Nat) : Prop :=
  ∀ a, Span p n a → ¬ Span q m a

structure Entry (base : Addr) (s : State) (bytes : List UInt8) : Prop where
  loaded : HasImage base s.mem
  running : s.status = .Running
  pc : s.pc = base
  stackAligned : s.sp.toNat % 16 = 0
  alignment : ∀ r ∈ [Reg.x0, x1, x2], (s.readReg64 r).toNat % 8 = 0
  span : ∀ rn ∈ [(Reg.x0, bytes.length), (x1, 8), (x2, 8)],
    (s.readReg64 rn.1).toNat + rn.2 ≤ 2^64
  countFits : bytes.length < 2^64
  separate : ∀ rn ∈ [(Reg.x0, bytes.length), (x1, 8)],
    Apart (s.readReg64 x2) 8 (s.readReg64 rn.1) rn.2
  codeSeparate : Apart (s.readReg64 x2) 8 base (4 * words.length)
  returnOutside : ∀ i : Fin 16, s.readReg64 .lr ≠ atByte base (4 * i.val)
  countReadable : s.mem.canRead (s.readReg64 x1) 8 = true
  count : s.mem.read64 (s.readReg64 x1) = BitVec.ofNat 64 bytes.length
  data : ∀ i : Fin bytes.length,
    s.mem.canRead (atByte (s.readReg64 .x0) i.val) 1 = true ∧
    s.mem.read8 (atByte (s.readReg64 .x0) i.val) = bytes[i].toBitVec
  writable : s.mem.canWrite (s.readReg64 x2) 8 = true

def referenceMemory (s : State) (bytes : List UInt8) : Memory :=
  s.mem.write64 (s.readReg64 x2) (digest bytes)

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

def loopSites (i : Nat) : Nat → List (Nat × Nat)
  | 0 => [7, 13, 14, 15].map (·, i)
  | n + 1 => [7, 8, 9, 10, 11, 12].map (·, i) ++ loopSites (i + 1) n

def eventAt (base : Addr) (entry : State) (site : Nat × Nat) : Access :=
  (atByte base (4 * site.1), match site.1 with
    | 0 => some (false, entry.readReg64 x1, 8)
    | 8 => some (false, atByte (entry.readReg64 .x0) site.2, 1)
    | 13 => some (true, entry.readReg64 x2, 8)
    | _ => none)

def callTrace (base : Addr) (s : State) (bytes : List UInt8) : List Access :=
  ([0, 1, 2, 3, 4, 5, 6].map (·, 0) ++ loopSites 0 bytes.length).map (eventAt base s)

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

end Libp2p.Hash.ARM64
