import Models.GsProposalARM64
import Models.VarintLengthARM64
import Proofs.MplexHeader

namespace Libp2p.GsProposal.ARM64

open Arm64
open MplexHeader (Span Disjoint)
open VarintLength.ARM64 (patchState)

abbrev Addr := BitVec 64

def config (s : State) : Addr := s.readReg64 .x0
def input (s : State) : Addr := s.readReg64 x1
def output (s : State) : Addr := s.readReg64 x2
def v12 (s : State) : Word := s.mem.read64 (config s + 640)
def v13 (s : State) : Word := s.mem.read64 (config s + 688)
def index (s : State) : Word := s.mem.read64 (input s)
def chosen (s : State) : Version := select (v12 s) (v13 s) (index s)
def result (s : State) : Word × Word := proposal (chosen s)

def literal (base : Addr) (v : Version) : Addr :=
  base + BitVec.ofNat 64 literalOffset + BitVec.ofNat 64 (16 * row v)

def HasLiterals (base : Addr) (m : Memory) : Prop :=
  ∀ v, m.canRead (literal base v) 8 = true ∧ m.canRead (literal base v + 8) 8 = true ∧
    m.read64 (literal base v) = (proposal v).1 ∧ m.read64 (literal base v + 8) = (proposal v).2

def referenceMemory (s : State) : Memory :=
  (s.mem.write64 (output s) (result s).1).write64 (output s + 8) (result s).2

def Protected (base : Addr) (s : State) (address : Addr) : Prop :=
  Span base 104 address ∨ Span (config s) configExtent address ∨ Span (input s) 8 address ∨
    Span (output s) outputBytes address ∨ Span (s.readReg64 .lr) 4 address

structure Entry (base : Addr) (s : State) : Prop where
  loaded : HasImage base s.mem
  literals : HasLiterals base s.mem
  running : s.status = .Running
  pc : s.pc = base
  codeExtent : base.toNat + 104 ≤ 2^64
  baseAligned : base.toNat % 8 = 0
  inputs : Valid (v12 s) (v13 s)
  configExtent : (config s).toNat + GsProposal.configExtent ≤ 2^64
  inputExtent : (input s).toNat + 8 ≤ 2^64
  outputExtent : (output s).toNat + outputBytes ≤ 2^64
  aligned : (config s).toNat % 8 = 0 ∧ (input s).toNat % 8 = 0 ∧ (output s).toNat % 8 = 0
  configReadable : s.mem.canRead (config s + 640) 8 = true ∧ s.mem.canRead (config s + 688) 8 = true
  inputReadable : s.mem.canRead (input s) 8 = true
  outputWritable : s.mem.canWrite (output s) 8 = true ∧ s.mem.canWrite (output s + 8) 8 = true
  configSeparate : Disjoint (output s) outputBytes (config s) GsProposal.configExtent
  indexSeparate : Disjoint (output s) outputBytes (input s) 8
  codeSeparate : Disjoint (output s) outputBytes base 104
  stackAligned : s.sp.toNat % 16 = 0
  returnAligned : (s.readReg64 .lr).toNat % 4 = 0
  returnExecutable : s.mem.canExec (s.readReg64 .lr) 4 = true
  returnSeparate : Disjoint (output s) outputBytes (s.readReg64 .lr) 4
  returnOutside : ¬ Span base 104 (s.readReg64 .lr)

abbrev Access := Addr × Option (Addr × Nat × Bool)

def observe (s : State) (i : Instr) : Access :=
  (s.pc, match i with
    | .ldr _ w _ _ mode => some ((evalAddrMode s mode).1, w.bytes, false)
    | .str w _ mode => some ((evalAddrMode s mode).1, w.bytes, true)
    | _ => none)

def accessGranted (s : State) (i : Instr) : Prop :=
  match i with
  | .ldr _ w _ _ mode => s.mem.canRead (evalAddrMode s mode).1 w.bytes = true
  | .str w _ mode => s.mem.canWrite (evalAddrMode s mode).1 w.bytes = true
  | _ => True

def eventAt (base : Addr) (s : State) (site : Nat) : Access :=
  (base + BitVec.ofNat 64 (4 * site), match site with
    | 0 => some (config s + 640, 8, false)
    | 1 => some (config s + 688, 8, false)
    | 2 => some (input s, 8, false)
    | 8 => some (literal base (chosen s), 8, false)
    | 9 => some (literal base (chosen s) + 8, 8, false)
    | 10 => some (output s, 8, true)
    | 11 => some (output s + 8, 8, true)
    | _ => none)

def path : List Nat := List.range 14

def callTrace (base : Addr) (s : State) : List Access := path.map (eventAt base s)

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
  | peer {trace initial final} (address : Addr) (byte : BitVec 8)
      (code : ∀ event ∈ trace, ∀ i : Fin 4, event.1 + BitVec.ofNat 64 i.val ≠ address)
      (data : ∀ event ∈ trace, ∀ p n w, event.2 = some (p, n, w) →
        ∀ i : Fin n, p + BitVec.ofNat 64 i.val ≠ address) :
      Interleaves p trace (patchState initial address byte) final →
      Interleaves p trace initial final

end Libp2p.GsProposal.ARM64
