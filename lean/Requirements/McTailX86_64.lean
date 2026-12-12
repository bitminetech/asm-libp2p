import Models.McTailX86_64
import Models.YamuxHeaderX86_64Trace

namespace Libp2p.McTail.X86_64
open X86

def field (s : Cpu) (offset : Nat) : Val := s.regs.rdi + BitVec.ofNat 64 offset
def stateSize (s : Cpu) : Nat := (s.mem.readSize .q s.regs.rdi).toNat
def entriesWord (s : Cpu) : Val := s.mem.readSize .q (field s entriesField)
def countWord (s : Cpu) : Val := s.mem.readSize .q (field s capacityField)
def headWord (s : Cpu) : Val := s.mem.readSize .q (field s headField)
def usedWord (s : Cpu) : Val := s.mem.readSize .q (field s usedField)
def indexWord (s : Cpu) : Val := s.mem.readSize .q (field s McArgs.indexField)
def strideWord (s : Cpu) : Val := s.mem.readSize .q (field s strideField)
def expected (s : Cpu) : Nat × Nat :=
  result (entriesWord s).toNat (countWord s).toNat (strideWord s).toNat
    (headWord s).toNat (usedWord s).toNat
def resultOffset (s : Cpu) : Val := BitVec.ofNat 64 (expected s).1
def resultIndex (s : Cpu) : Val := BitVec.ofNat 64 (expected s).2
def referenceMemory (s : Cpu) : Mem :=
  (s.mem.writeSize .q s.regs.rsi (resultOffset s)).writeSize .q (s.regs.rsi + 8) (resultIndex s)

def Fits (s : Cpu) : Prop :=
  let pair := expected s
  if (usedWord s).toNat = 0 then pair = (0, 0) else
    0 < pair.1 ∧ pair.1 % 8 = 0 ∧ pair.1 + (strideWord s).toNat ≤ (indexWord s).toNat ∧
      pair.1 + (strideWord s).toNat ≤ stateSize s ∧ pair.2 < (countWord s).toNat

def InOutput (a base : Val) : Prop := ∃ i : Fin 16, a = base + BitVec.ofNat 64 i.val
def InWord (a base : Val) : Prop := ∃ i : Fin 8, a = base + BitVec.ofNat 64 i.val

def InState (s : Cpu) (a : Val) : Prop :=
  ∃ i < stateSize s, a = s.regs.rdi + BitVec.ofNat 64 i

structure Entry (base : Val) (s : Cpu) : Prop where
  loaded : ImageLoaded base s.mem
  running : s.ms = none
  pc : s.rip = base
  layout : Layout (stateSize s) (entriesWord s).toNat (countWord s).toNat (indexWord s).toNat (strideWord s).toNat
    (headWord s).toNat (usedWord s).toNat
  stateSpan : s.regs.rdi.toNat + stateSize s ≤ 2^64
  stateCanonical : ∀ i < stateSize s, canonical (field s i) = true
  outputSpan : s.regs.rsi.toNat + 16 ≤ 2^64
  aligned : s.regs.rdi.toNat % 8 = 0 ∧ s.regs.rsi.toNat % 8 = 0
  outputCanonical : ∀ i : Fin 16, canonical (s.regs.rsi + BitVec.ofNat 64 i.val) = true
  stackCanonical : ∀ i : Fin 8, canonical (s.regs.rsp + BitVec.ofNat 64 i.val) = true
  stackAligned : s.regs.rsp.toNat % 16 = 8
  disjoint : ∀ address, InOutput address s.regs.rsi → ¬ InState s address
  outputSeparate : ∀ i : Fin 16, ∀ j : Fin 8,
    s.regs.rsi + BitVec.ofNat 64 i.val ≠ s.regs.rsp + BitVec.ofNat 64 j.val
  codeSeparate : ∀ i : Fin 16, ∀ j : Fin image.length,
    s.regs.rsi + BitVec.ofNat 64 i.val ≠ base + BitVec.ofNat 64 j.val
  returnCanonical : canonical (s.mem.readSize .q s.regs.rsp) = true
  returnOutside : ∀ off ∈ offsets, s.mem.readSize .q s.regs.rsp ≠ base + BitVec.ofNat 64 off

def path : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18]

abbrev Access := Bool × Val × Nat
abbrev Event := Val × List Access

def eventAt (base state output stack : Val) (site : Nat) : Event :=
  (base + BitVec.ofNat 64 offsets[site]!, match site with
    | 0 => [(false, state + BitVec.ofNat 64 usedField, 8)]
    | 1 => [(false, state + BitVec.ofNat 64 headField, 8)]
    | 2 => [(false, state + BitVec.ofNat 64 capacityField, 8)]
    | 8 => [(false, state + BitVec.ofNat 64 strideField, 8)]
    | 10 => [(false, state + BitVec.ofNat 64 entriesField, 8)]
    | 15 => [(true, output, 8)]
    | 16 => [(true, output + 8, 8)]
    | 18 => [(false, stack, 8)]
    | _ => [])

def observation (s : Cpu) (inst : Instr) : Event :=
  (s.rip, match inst.op with
    | .imulr size _ src _ | .bin .add size _ src =>
      YamuxHeader.X86_64.operandAccess false size s (s.rip + BitVec.ofNat 64 inst.len) src
    | _ => YamuxHeader.X86_64.candidateDataAccess inst s)

def callTrace (base : Val) (s : Cpu) : List Event :=
  path.map (eventAt base s.regs.rdi s.regs.rsi s.regs.rsp)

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

end Libp2p.McTail.X86_64
