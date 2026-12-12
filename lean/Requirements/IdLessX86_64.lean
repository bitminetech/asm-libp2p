import Models.IdLessX86_64
import Models.YamuxHeaderX86_64Trace

namespace Libp2p.IdLess.X86_64
open X86

abbrev Addr := Val

def atByte (p : Addr) (n : Nat) : Addr := p + BitVec.ofNat 64 n

def Span (p : Addr) (n : Nat) (a : Addr) : Prop :=
  ∃ i : Fin n, a = atByte p i.val

def Apart (p : Addr) (n : Nat) (q : Addr) (m : Nat) : Prop :=
  ∀ a, Span p n a → ¬ Span q m a

def args (s : Cpu) (b : Input) : List (Val × Nat) :=
  [(s.regs.rdi, b.left.length), (s.regs.rsi, 8), (s.regs.rdx, b.right.length),
   (s.regs.rcx, 8), (s.regs.r8, 8)]

structure Entry (base : Addr) (s : Cpu) (b : Input) : Prop where
  loaded : ImageLoaded base s.mem
  running : s.ms = none
  pc : s.rip = base
  aligned : ∀ a ∈ args s b, a.1.toNat % 8 = 0
  span : ∀ a ∈ args s b, a.1.toNat + a.2 ≤ 2^64
  buffersCanonical : ∀ a ∈ args s b, ∀ i : Fin a.2, canonical (atByte a.1 i.val) = true
  codeCanonical : ∀ offset ∈ offsets, canonical (atByte base offset) = true
  stackAligned : s.regs.rsp.toNat % 16 = 8
  stackCanonical : ∀ i : Fin 8, canonical (atByte s.regs.rsp i.val) = true
  stackSpan : s.regs.rsp.toNat + 8 ≤ 2^64
  separate : ∀ a ∈ (args s b).take 4, Apart s.regs.r8 8 a.1 a.2
  stackSeparate : Apart s.regs.r8 8 s.regs.rsp 8
  codeSeparate : Apart s.regs.r8 8 base image.length
  returnCanonical : canonical (s.mem.readSize .q s.regs.rsp) = true
  returnOutside : ∀ offset ∈ offsets, s.mem.readSize .q s.regs.rsp ≠ atByte base offset
  leftLength : s.mem.readSize .q s.regs.rsi = BitVec.ofNat 64 b.left.length
  rightLength : s.mem.readSize .q s.regs.rcx = BitVec.ofNat 64 b.right.length
  leftData : ∀ i : Fin b.left.length,
    s.mem.readSize .b (atByte s.regs.rdi i.val) = (b.left[i].toBitVec).setWidth 64
  rightData : ∀ i : Fin b.right.length,
    s.mem.readSize .b (atByte s.regs.rdx i.val) = (b.right[i].toBitVec).setWidth 64

def referenceMemory (s : Cpu) (b : Input) : Mem :=
  s.mem.writeSize .q s.regs.r8 (BitVec.ofNat 64 b.result)

abbrev Access := Bool × Val × Nat
abbrev Event := Val × List Access

def finishSites (less : Bool) : List Nat :=
  if less then [21, 22, 23, 24] else [19, 20, 22, 23, 24]

def loopSites (i : Nat) : List UInt8 → List UInt8 → List (Nat × Nat)
  | x :: xs, y :: ys =>
    if x.toNat < y.toNat then
      ([6, 7, 8, 9, 10, 11, 12, 13] ++ finishSites true).map (·, i)
    else if y.toNat < x.toNat then
      ([6, 7, 8, 9, 10, 11, 12, 13, 14] ++ finishSites false).map (·, i)
    else
      [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16].map (·, i) ++ loopSites (i + 1) xs ys
  | [], [] => ([6, 7, 17, 18] ++ finishSites false).map (·, i)
  | [], _ :: _ => ([6, 7, 17, 18] ++ finishSites true).map (·, i)
  | _ :: _, [] => ([6, 7, 17, 18] ++ finishSites false).map (·, i)

def eventAt (base : Val) (s : Cpu) (site : Nat × Nat) : Event :=
  (atByte base offsets[site.1]!, match site.1 with
    | 0 => [(false, s.regs.rsi, 8)]
    | 1 => [(false, s.regs.rcx, 8)]
    | 8 => [(false, atByte s.regs.rdi site.2, 1)]
    | 9 => [(false, atByte s.regs.rdx site.2, 1)]
    | 22 => [(true, s.regs.r8, 8)]
    | 24 => [(false, s.regs.rsp, 8)]
    | _ => [])

def observation (s : Cpu) (i : Instr) : Event :=
  (s.rip, match i.op with
    | .movx _ _ width _ src =>
      YamuxHeader.X86_64.operandAccess false width s (s.rip + BitVec.ofNat 64 i.len) src
    | _ => YamuxHeader.X86_64.candidateDataAccess i s)

def callTrace (base : Addr) (s : Cpu) (b : Input) : List Event :=
  ([0, 1, 2, 3, 4, 5].map (·, 0) ++ loopSites 0 b.left b.right).map (eventAt base s)

inductive Runs (base : Val) : Nat → Cpu → Cpu → Prop
  | refl (s : Cpu) : Runs base 0 s s
  | step {s final : Cpu} {i : Instr} {n : Nat} :
    s.ms = none → fetch base s = some i → Runs base n (step i s) final →
    Runs base (n + 1) s final

inductive ObservedStep (base : Val) : Cpu → Cpu → Event → Prop
  | exec {s : Cpu} (index : Fin (instructions).length) (running : s.ms = none)
      (fetched : fetch base s = some (instructions)[index.val]) :
      ObservedStep base s (step (instructions)[index.val] s) (observation s (instructions)[index.val])

inductive Retires (base : Val) : List Event → Cpu → Cpu → Prop
  | done (s : Cpu) : Retires base [] s s
  | next {event trace s t final} : ObservedStep base s t event →
      Retires base trace t final → Retires base (event :: trace) s final

inductive Interleaves (base : Val) : List Event → Cpu → Cpu → Prop
  | done (s : Cpu) : Interleaves base [] s s
  | cpu {event trace s t final} : ObservedStep base s t event →
      Interleaves base trace t final → Interleaves base (event :: trace) s final
  | peer {trace s final} (address : Val) (byte : BitVec 8) :
      Interleaves base trace {s with mem := s.mem.write address byte} final →
      Interleaves base trace s final

end Libp2p.IdLess.X86_64
