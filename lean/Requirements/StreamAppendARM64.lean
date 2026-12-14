import Models.StreamAppendARM64
import Requirements.WantsPartialARM64
import Proofs.Baseline

namespace Libp2p.StreamAppend.ARM64

open Arm64
open MplexHeader (Span)
open VarintLength.ARM64 (StepsN ambient applyStateWrites)

abbrev Access := WantsPartial.ARM64.Access
abbrev observed := WantsPartial.ARM64.observed
abbrev granted := WantsPartial.ARM64.granted

def site (base : Word) (n : Nat) : Word := base + BitVec.ofNat 64 (4 * n)
def tailWord (i : Input) : Word := address i.slot tailOffset
def countWord (i : Input) : Word := address i.slot bytesOffset
def chunkLength (i : Input) : Word := address (i.state + i.incoming.offset) lengthOffset

def loan (i : Input) (a : Word) : Prop := ∃ (w : Word × Word), w ∈ writes i ∧ Span w.1 8 a

def frame (base : Word) (i : Input) (s : State) (a : Word) : Prop :=
  Span base 72 a ∨ Span i.state i.extent a ∨ Span i.query 16 a ∨ Span (s.readReg64 .lr) 4 a

structure Entry (base : Word) (i : Input) (s : State) : Prop where
  wellFormed : i.Valid
  arguments : s.readReg64 .x0 = i.state ∧ s.readReg64 x1 = i.query
  words : i.read = s.mem.read64
  loaded : HasImage base s.mem
  pc : s.pc = base
  running : s.status = .Running
  stack : s.sp.toNat % 16 = 0
  returnAligned : (s.readReg64 .lr).toNat % 4 = 0
  returnExec : s.mem.canExec (s.readReg64 .lr) 4 = true
  returnOutside : ¬ Span base 72 (s.readReg64 .lr)
  separate : ∀ a, Span i.state i.extent a →
    ¬ Span i.query 16 a ∧ ¬ Span base 72 a ∧ ¬ Span (s.readReg64 .lr) 4 a
  canRead : ∀ a ∈ [i.query, address i.query 8, tailWord i, countWord i, chunkLength i],
    s.mem.canRead a 8 = true
  canWrite : ∀ w ∈ writes i, s.mem.canWrite w.1 8 = true

def data (i : Input) (n : Nat) : List (Word × Nat × Bool) :=
  match n with
  | 0 => [(i.query,8,false)]
  | 1 => [(address i.query 8,8,false)]
  | 4 => [(tailWord i,8,false)]
  | 5 => [(countWord i,8,false)]
  | 6 => [(chunkLength i,8,false)]
  | 9 | 12 => [(updatedLink i,8,true)]
  | 13 => [(tailWord i,8,true)]
  | 15 => [(countWord i,8,true)]
  | _ => []

def route (i : Input) : List Nat :=
  List.range 9 ++ (if i.queue.isEmpty then [9,10] else [11,12]) ++ [13,14,15,16,17]

def eventAt (base : Word) (i : Input) (n : Nat) : Access := (site base n, data i n)

def callTrace (base : Word) (i : Input) : List Access := (route i).map (eventAt base i)

inductive Retired (base : Word) : State → State → Access → Prop
  | step {s : State} (n : Fin 18) (live : s.status = .Running) (atSite : s.pc = site base n)
      (fetch : (program base).fetchMem s.mem s.pc = some instructions[n.val]!)
      (permit : granted s instructions[n.val]!) :
      Retired base s ((program base).evalInst instructions[n.val]! s) (observed s instructions[n.val]!)

inductive Retires (base : Word) : List Access → State → State → Prop
  | done (s : State) : Retires base [] s s
  | next : Retired base s t e → Retires base es t u → Retires base (e :: es) s u

abbrev PeerWrite := Word × BitVec 8

inductive Interleaves (base : Word) : List Access → List (List PeerWrite) → State → State → Prop
  | done (s : State) (tail : List PeerWrite) : Interleaves base [] [tail] s (applyStateWrites s tail)
  | cpu : Retired base (applyStateWrites s batch) t e →
      Interleaves base rest slots t u → Interleaves base (e :: rest) (batch :: slots) s u

def referenceMemory (i : Input) (m : Memory) : Memory :=
  (writes i).foldl (fun mem (a, v) => mem.write64 a v) m

def Run (base : Word) (i : Input) (s t : State) : Prop := Retires base (callTrace base i) s t

def PreservedRegs (s t : State) : Prop :=
  ∀ r : BitVec 5, r ∉ [0#5,1#5,2#5,3#5,4#5,5#5,6#5] →
    t.readReg64 (.gpr r) = s.readReg64 (.gpr r)

def Public (i j : Input) : Prop :=
  i.state = j.state ∧ i.query = j.query ∧ i.stream = j.stream ∧
    i.incoming.offset = j.incoming.offset ∧ i.queue.isEmpty = j.queue.isEmpty ∧
    last i.queue = last j.queue

def timingSafe : Instr → Bool
  | .ldr .W64 .X64 false _ (.Offset _ _) | .str .X64 _ (.Offset _ _)
  | .addSubShift .W64 .ADD _ _ _ .LSL 0 | .addSubImm .W64 .ADDS .xzr _ 1 false
  | .bCond .NE _ | .b _ | .moveWide .W64 .MOVZ .x0 0 0 | .ret .lr => true
  | _ => false

def requirements : Discv5.Baseline.Requirements where
  image := Discv5.Baseline.arm64Image words
  reference := ∀ base i s, Entry base i s → ∃ t, Run base i s t ∧
    t.readReg64 .x0 = 0 ∧ t.mem = referenceMemory i s.mem ∧
    links i.state t.mem.read64 (reference i) ∧
    t.mem.read64 (address i.slot headOffset) = first (reference i) ∧
    t.mem.read64 (tailWord i) = last (reference i) ∧
    t.mem.read64 (countWord i) = BitVec.ofNat 64 (pending (reference i)) ∧
    (reference i).Pairwise (fun x y => apart x.block y.block) ∧
    (∀ chunk ∈ reference i, chunk.live i.extent)
  abi := ∀ base i s, Entry base i s → ∃ t, Run base i s t ∧
    t.pc = s.readReg64 .lr ∧ t.sp = s.sp ∧ t.status = s.status ∧ PreservedRegs s t
  memorySafety := ∀ base i s, Entry base i s → ∃ t, Run base i s t ∧
    (∀ a, ¬ loan i a → t.mem.cells a = s.mem.cells a) ∧ (∀ a, t.mem.perm a = s.mem.perm a) ∧
    ∀ e ∈ callTrace base i, ∀ a n w, (a,n,w) ∈ e.2 → ∀ j : Fin n,
      (if w then loan i (address a j) else Span i.query 16 (address a j) ∨ Span i.state i.extent (address a j))
  termination := ∀ base i s, Entry base i s → ∃ t, Run base i s t ∧
    StepsN (program base) 16 s t ∧ (∀ u, StepsN (program base) 16 s u → u = t) ∧
    t.pc = s.readReg64 .lr ∧ ∀ o ∈ callTrace base i, o.1 ≠ s.readReg64 .lr
  concurrency := ∀ base i s, Entry base i s → ∀ slots : List (List PeerWrite),
    slots.length = (callTrace base i).length + 1 →
    (∀ w ∈ slots.flatten, s.mem.canWrite w.1 1 = true ∧ ¬ frame base i s w.1) →
    ∃ t, Run base i s t ∧ t.mem = referenceMemory i s.mem ∧
      Interleaves base (callTrace base i) slots s (applyStateWrites t slots.flatten) ∧
      ∀ a, Span i.state i.extent a →
        (applyStateWrites t slots.flatten).mem.cells a = (referenceMemory i s.mem).cells a
  publicTrace := ∀ base i j s t, Entry base i s → Entry base j t → Public i j →
    s.readReg64 .lr = t.readReg64 .lr →
    ∃ u v, Run base i s u ∧ Run base j t v ∧ callTrace base i = callTrace base j
  disclosure := ∀ base i s, Entry base i s → ∃ t, Run base i s t ∧
    t.readReg64 .x0 = 0 ∧ t.mem = referenceMemory i s.mem ∧ ambient t = ambient s
  timing := instructions.all timingSafe = true ∧
    ∀ base i s, Entry base i s → ∃ t, Run base i s t ∧ StepsN (program base) 16 s t
  effects := ∀ base i s, Entry base i s → ∃ t, Run base i s t ∧ ambient t = ambient s ∧ t.trace = s.trace

end Libp2p.StreamAppend.ARM64
