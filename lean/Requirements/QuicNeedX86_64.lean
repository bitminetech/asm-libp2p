import Models.QuicNeedX86_64
import Requirements.QuicNeed
import Models.YamuxHeaderX86_64Trace

namespace Libp2p.QuicNeed.X86_64
open X86

def kind (s : Cpu) : Val := s.mem.readSize .q (s.regs.rdi + 8)
def size (s : Cpu) : Val := s.mem.readSize .q s.regs.rdi
def count (s : Cpu) : Val :=
  if kind s = 1 then s.mem.readSize .q (s.regs.rdi + 56)
  else if kind s = 7 then s.mem.readSize .q (s.regs.rdi + 24) else 0
def result (s : Cpu) : Val := BitVec.ofNat 64 (bytesNeeded (kind s).toNat (size s).toNat (count s).toNat)
def referenceMemory (s : Cpu) : Mem := s.mem.writeSize .q s.regs.rsi (result s)
def InBytes (a base : Val) (width : Nat) : Prop := ∃ i : Fin width, a = base + BitVec.ofNat 64 i.val
def InWord (a base : Val) : Prop := InBytes a base 8

structure Entry (base : Val) (s : Cpu) : Prop where
  loaded : ImageLoaded base s.mem
  running : s.ms = none
  pc : s.rip = base
  inputSpan : ∃ available, Valid available (kind s).toNat (size s).toNat (count s).toNat ∧
    s.regs.rdi.toNat + available ≤ 2^64
  codeCanonical : ∀ off ∈ offsets, canonical (base + BitVec.ofNat 64 off) = true
  outputSpan : s.regs.rsi.toNat + 8 ≤ 2^64
  aligned : s.regs.rdi.toNat % 8 = 0 ∧ s.regs.rsi.toNat % 8 = 0
  inputCanonical : ∀ i : Fin (size s).toNat, canonical (s.regs.rdi + BitVec.ofNat 64 i.val) = true
  outputCanonical : ∀ i : Fin 8, canonical (s.regs.rsi + BitVec.ofNat 64 i.val) = true
  stackCanonical : ∀ i : Fin 8, canonical (s.regs.rsp + BitVec.ofNat 64 i.val) = true
  stackAligned : s.regs.rsp.toNat % 16 = 8
  disjoint : ∀ address, InWord address s.regs.rsi → ¬ InBytes address s.regs.rdi (size s).toNat
  outputSeparate : ∀ i : Fin 8, ∀ j : Fin 8,
    s.regs.rsi + BitVec.ofNat 64 i.val ≠ s.regs.rsp + BitVec.ofNat 64 j.val
  codeSeparate : ∀ i : Fin 8, ∀ j : Fin image.length,
    s.regs.rsi + BitVec.ofNat 64 i.val ≠ base + BitVec.ofNat 64 j.val
  returnCanonical : canonical (s.mem.readSize .q s.regs.rsp) = true
  returnOutside : ∀ off ∈ offsets, s.mem.readSize .q s.regs.rsp ≠ base + BitVec.ofNat 64 off

def path (tag : Val) : List Nat :=
  [0, 1, 2] ++
    (if tag = 1 then [3, 4] else
      [5, 6] ++ (if tag = 7 then [7, 8, 9, 10] else
        [11, 12] ++ (if tag = 2 then [13, 14] else
          [15, 16] ++ (if tag = 3 then [23] else
            [17, 18] ++ (if tag = 4 then [23] else
              [19, 20] ++ (if tag = 5 then [23] else [21, 22])))))) ++
    [24, 25, 26]

abbrev Access := Bool × Val × Nat
abbrev Event := Val × List Access

def eventAt (base input output stack : Val) (site : Nat) : Event :=
  (base + BitVec.ofNat 64 offsets[site]!, match site with
    | 0 => [(false, input + 8, 8)]
    | 3 => [(false, input, 8)]
    | 7 => [(false, input + 24, 8)]
    | 24 => [(true, output, 8)]
    | 26 => [(false, stack, 8)]
    | _ => [])

def observation (s : Cpu) (inst : Instr) : Event :=
  (s.rip, YamuxHeader.X86_64.candidateDataAccess inst s)

def callTrace (base : Val) (s : Cpu) : List Event :=
  (path (kind s)).map (eventAt base s.regs.rdi s.regs.rsi s.regs.rsp)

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

end Libp2p.QuicNeed.X86_64
