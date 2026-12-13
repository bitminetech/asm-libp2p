import Models.StreamAppendX86_64
import Models.VarintLengthX86_64Trace
import Models.YamuxHeaderX86_64Trace
import Proofs.Baseline

namespace Libp2p.StreamAppend.X86_64

open X86

abbrev Access := Bool × Val × Nat
abbrev Event := Val × List Access
def InBytes (a base : Val) (n : Nat) : Prop := ∃ j : Fin n, a = address base j


def site (base : Val) (n : Nat) : Val := base + BitVec.ofNat 64 offsets[n]!
def reads (i : Input) : List Val :=
  [i.query, address i.query 8, address i.slot tailOffset, address i.slot bytesOffset,
    address (i.state + i.incoming.offset) lengthOffset]

structure Entry (base : Val) (i : Input) (s : Cpu) : Prop where
  wellFormed : i.Valid
  arguments : s.regs.rdi = i.state ∧ s.regs.rsi = i.query
  words : i.read = s.mem.readSize .q
  loaded : ImageLoaded base s.mem
  running : s.ms = none
  pc : s.rip = base
  codeCanonical : ∀ j : Fin image.length, canonical (address base j) = true
  codeExtent : base.toNat + image.length ≤ 2 ^ 64
  owned : ∀ a, InBytes a i.state i.extent →
    ¬ InBytes a base image.length ∧ ¬ InBytes a i.query 16 ∧ ¬ InBytes a s.regs.rsp 8
  readable : ∀ p ∈ reads i, ∀ j : Fin 8, canonical (address p j) = true
  writable : ∀ w ∈ writes i, ∀ j : Fin 8, canonical (address w.1 j) = true
  stackAligned : s.regs.rsp.toNat % 16 = 8
  stackExtent : s.regs.rsp.toNat + 8 < 2 ^ 64
  stackCanonical : ∀ j : Fin 8, canonical (address s.regs.rsp j) = true
  returnCanonical : canonical (s.mem.readSize .q s.regs.rsp) = true
  returnOutside : ∀ off ∈ offsets, s.mem.readSize .q s.regs.rsp ≠ base + BitVec.ofNat 64 off

def route (i : Input) : List Nat :=
  List.range 8 ++ (if i.queue.isEmpty then [8,9] else [10]) ++ [11,12,13,14,15]

def data (i : Input) (stack : Val) (n : Nat) : List Access :=
  match n with
  | 0 => [(false,i.query,8)]
  | 1 => [(false,address i.query 8,8)]
  | 3 => [(false,address i.slot tailOffset,8)]
  | 4 => [(false,address i.slot bytesOffset,8)]
  | 5 => [(false,address (i.state + i.incoming.offset) lengthOffset,8)]
  | 8 | 10 => [(true,updatedLink i,8)]
  | 11 => [(true,address i.slot tailOffset,8)]
  | 13 => [(true,address i.slot bytesOffset,8)]
  | 15 => [(false,stack,8)]
  | _ => []

def eventAt (base : Val) (i : Input) (stack : Val) (n : Nat) : Event :=
  (site base n, data i stack n)

def callTrace (base : Val) (i : Input) (s : Cpu) : List Event :=
  (route i).map (eventAt base i s.regs.rsp)

def observation (s : Cpu) (inst : Instr) : Event :=
  (s.rip, YamuxHeader.X86_64.candidateDataAccess inst s)

inductive Runs (base : Val) : Nat → Cpu → Cpu → Prop
  | refl (s : Cpu) : Runs base 0 s s
  | step : s.ms = none → fetch base s = some i → Runs base n (step i s) final →
    Runs base (n + 1) s final

inductive Retired (base : Val) : Cpu → Cpu → Event → Prop
  | exec {s : Cpu} (index : Fin instructions.length) (running : s.ms = none)
      (fetched : fetch base s = some instructions[index.val]) :
      Retired base s (step instructions[index.val] s) (observation s instructions[index.val])

inductive Retires (base : Val) : List Event → Cpu → Cpu → Prop
  | done (s : Cpu) : Retires base [] s s
  | next : Retired base s t event → Retires base trace t u → Retires base (event :: trace) s u

abbrev PeerWrite := Val × BitVec 8

def applyWrites (s : Cpu) (writes : List PeerWrite) : Cpu :=
  writes.foldl (fun t (a, b) => { t with mem := t.mem.write a b }) s

inductive Interleaves (base : Val) : List Event → List (List PeerWrite) → Cpu → Cpu → Prop
  | done (s : Cpu) (tail : List PeerWrite) : Interleaves base [] [tail] s (applyWrites s tail)
  | cpu : Retired base (applyWrites s batch) t e →
    Interleaves base rest slots t u → Interleaves base (e :: rest) (batch :: slots) s u

def referenceMemory (i : Input) (m : Mem) : Mem :=
  (writes i).foldl (fun mem (a, v) => mem.writeSize .q a v) m

def Protected (base : Val) (i : Input) (s : Cpu) (a : Val) : Prop :=
  InBytes a base image.length ∨ InBytes a i.state i.extent ∨ InBytes a i.query 16 ∨ InBytes a s.regs.rsp 8

end Libp2p.StreamAppend.X86_64

namespace Libp2p.StreamAppend.X86_64

open X86
open VarintLength.X86_64 (StateEq ambient)

def Run (base : Val) (i : Input) (s t : Cpu) : Prop := Retires base (callTrace base i s) s t

def loan (i : Input) (a : Val) : Prop := ∃ w ∈ writes i, InBytes a w.1 8

def Public (i j : Input) : Prop :=
  i.state = j.state ∧ i.query = j.query ∧ i.stream = j.stream ∧
  i.incoming.offset = j.incoming.offset ∧ i.queue.isEmpty = j.queue.isEmpty ∧ last i.queue = last j.queue

def timingSafe (inst : Instr) : Bool :=
  match inst.op with
  | .mov .q _ _ | .bin .add .q (.reg _ _) (.reg _ _) | .bin .cmp .q (.reg _ _) (.imm _)
  | .jcc .ne _ | .jmp (.rel _) | .bin .xor .d (.reg _ _) (.reg _ _) | .ret => true
  | _ => false

def requirements : Discv5.Baseline.Requirements where
  image := image
  reference := ∀ base i s, Entry base i s → ∃ t, Run base i s t ∧ t.regs.rax = 0 ∧
    t.mem = referenceMemory i s.mem ∧ links i.state (t.mem.readSize .q) (reference i) ∧
    t.mem.readSize .q (address i.slot headOffset) = first (reference i) ∧
    t.mem.readSize .q (address i.slot tailOffset) = last (reference i) ∧
    t.mem.readSize .q (address i.slot bytesOffset) = BitVec.ofNat 64 (pending (reference i)) ∧
    (reference i).Pairwise (fun x y => apart x.block y.block) ∧ (∀ c ∈ reference i, c.live i.extent)
  abi := ∀ base i s, Entry base i s → ∃ t, Run base i s t ∧
    t.rip = s.mem.readSize .q s.regs.rsp ∧ t.regs.rsp = s.regs.rsp + 8 ∧ t.ms = s.ms ∧
    ∀ r : GPR, r ∉ [.rax,.rsi,.rdx,.rcx,.r8,.rsp] → t.regs.get r = s.regs.get r
  memorySafety := ∀ base i s, Entry base i s → ∃ t, Run base i s t ∧
    (∀ a, ¬ loan i a → t.mem.read a = s.mem.read a) ∧
    ∀ event ∈ callTrace base i s, ∀ w a n, (w,a,n) ∈ event.2 → ∀ j : Fin n,
      if w then loan i (address a j) else InBytes (address a j) i.query 16 ∨
        InBytes (address a j) i.state i.extent ∨ InBytes (address a j) s.regs.rsp 8
  termination := ∀ base i s, Entry base i s → ∃ t, Run base i s t ∧
    let count := if i.queue.isEmpty then 15 else 14
    Runs base count s t ∧ (∀ u, Runs base count s u → u = t) ∧
    t.rip = s.mem.readSize .q s.regs.rsp ∧
      ∀ event ∈ callTrace base i s, event.1 ≠ s.mem.readSize .q s.regs.rsp
  concurrency := ∀ base i s, Entry base i s → ∀ slots : List (List PeerWrite),
    slots.length = (callTrace base i s).length + 1 →
    (∀ w ∈ slots.flatten, canonical w.1 = true ∧ ¬ Protected base i s w.1) →
    ∃ t u, Run base i s t ∧ t.regs.rax = 0 ∧ t.mem = referenceMemory i s.mem ∧
      Interleaves base (callTrace base i s) slots s u ∧ StateEq (applyWrites t slots.flatten) u ∧
      ∀ a, InBytes a i.state i.extent → u.mem.read a = (referenceMemory i s.mem).read a
  publicTrace := ∀ base i j s t, Entry base i s → Entry base j t → Public i j →
    s.regs.rsp = t.regs.rsp → s.mem.readSize .q s.regs.rsp = t.mem.readSize .q t.regs.rsp →
    ∃ u v, Run base i s u ∧ Run base j t v ∧ callTrace base i s = callTrace base j t
  disclosure := ∀ base i s, Entry base i s → ∃ t, Run base i s t ∧ t.regs.rax = 0 ∧
    t.mem = referenceMemory i s.mem ∧ ambient t = ambient s ∧ t.oracle.bits = s.oracle.bits
  timing := instructions.all timingSafe = true ∧ ∀ base i s, Entry base i s →
    ∃ t, Run base i s t ∧ Runs base (if i.queue.isEmpty then 15 else 14) s t
  effects := ∀ base i s, Entry base i s → ∃ t, Run base i s t ∧ t.ms = s.ms ∧ ambient t = ambient s

end Libp2p.StreamAppend.X86_64
