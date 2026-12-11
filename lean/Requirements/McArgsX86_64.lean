import Models.McArgsX86_64
import Models.YamuxHeaderX86_64Trace

namespace Libp2p.McArgs.X86_64
open X86

def indexAddress (s : Cpu) : Val := s.regs.rdi + 1408
def countAddress (s : Cpu) : Val := s.regs.rdi + 1400
def entriesAddress (s : Cpu) : Val := s.regs.rdi + 1392
def strideAddress (s : Cpu) : Val := s.regs.rdi + 1416
def stateBytes (s : Cpu) : Nat := (s.mem.readSize .q s.regs.rdi).toNat

def output (s : Cpu) (i : Fin 4) : Val :=
  match i.val with
  | 0 => s.regs.rsi
  | 1 => s.regs.rdx
  | 2 => s.regs.rcx
  | _ => s.regs.r8

def description (s : Cpu) : Description :=
  describe (s.mem.readSize .q (entriesAddress s)).toNat (s.mem.readSize .q (countAddress s)).toNat
    (s.mem.readSize .q (indexAddress s)).toNat (s.mem.readSize .q (strideAddress s)).toNat

def resultWord (s : Cpu) (i : Fin 4) : Val :=
  let d := description s
  BitVec.ofNat 64 (match i.val with
    | 0 => d.indexOffset
    | 1 => d.slots
    | 2 => d.entriesOffset
    | _ => d.stride)

def storeOutput (s : Cpu) (m : Mem) (i : Fin 4) : Mem :=
  m.writeSize .q (output s i) (resultWord s i)

def resultMemory (s : Cpu) : Mem :=
  storeOutput s (storeOutput s (storeOutput s (storeOutput s s.mem 0) 1) 2) 3

def Span (base : Val) (n : Nat) (a : Val) : Prop := ∃ i < n, a = base + BitVec.ofNat 64 i
def OutputByte (s : Cpu) (a : Val) : Prop := ∃ i : Fin 4, Span (output s i) 8 a
def ReturnWord (s : Cpu) : Val := s.mem.readSize .q s.regs.rsp

structure Entry (base : Val) (s : Cpu) : Prop where
  loaded : ImageLoaded base s.mem
  running : s.ms = none
  pc : s.rip = base
  layout : Layout (stateBytes s) (s.mem.readSize .q (entriesAddress s)).toNat
    (s.mem.readSize .q (countAddress s)).toNat (s.mem.readSize .q (indexAddress s)).toNat (s.mem.readSize .q (strideAddress s)).toNat
  stateSpan : s.regs.rdi.toNat + stateBytes s ≤ 2^64
  outputSpan : ∀ i, (output s i).toNat + 8 ≤ 2^64
  aligned : ∀ r ∈ ([.rdi, .rsi, .rdx, .rcx, .r8] : List GPR), (s.regs.get r).toNat % 8 = 0
  stackAligned : s.regs.rsp.toNat % 16 = 8
  separate : ∀ a, OutputByte s a →
    ¬(Span s.regs.rdi (stateBytes s) a ∨ Span base image.length a ∨ Span s.regs.rsp 8 a)
  outputsApart : ∀ i j : Fin 4, i ≠ j → ∀ a, Span (output s i) 8 a → ¬Span (output s j) 8 a
  canonical : ∀ p, (Span s.regs.rdi (stateBytes s) p ∨ OutputByte s p ∨ Span s.regs.rsp 8 p) →
    X86.canonical p = true
  returnCanonical : X86.canonical (ReturnWord s) = true
  returnOutside : ∀ off ∈ offsets, ReturnWord s ≠ base + BitVec.ofNat 64 off

abbrev Access := Bool × Val × Nat
abbrev Event := Val × List Access

def eventAt (base : Val) (s : Cpu) (site : Nat) : Event :=
  (base + BitVec.ofNat 64 offsets[site]!, match site with
    | 0 => [(false, indexAddress s, 8)]
    | 1 => [(true, output s 0, 8)]
    | 2 => [(false, countAddress s, 8)]
    | 4 => [(true, output s 1, 8)]
    | 5 => [(false, entriesAddress s, 8)]
    | 6 => [(true, output s 2, 8)]
    | 7 => [(false, strideAddress s, 8)]
    | 8 => [(true, output s 3, 8)]
    | 10 => [(false, s.regs.rsp, 8)]
    | _ => [])

def observation (s : Cpu) (inst : Instr) : Event :=
  (s.rip, YamuxHeader.X86_64.candidateDataAccess inst s)

def callTrace (base : Val) (s : Cpu) : List Event :=
  (List.range 11).map (eventAt base s)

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

end Libp2p.McArgs.X86_64
