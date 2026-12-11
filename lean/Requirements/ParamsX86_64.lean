import Models.ParamsX86_64
import Models.YamuxHeaderX86_64Trace

namespace Libp2p.Params.X86_64
open X86

def tableField (s : Cpu) : Val := s.regs.rdi + 1344
def stateSize (s : Cpu) : Nat := (s.mem.readSize .q s.regs.rdi).toNat
def tableCount (s : Cpu) : Nat := (s.mem.readSize .q (tableField s + 8)).toNat
def tableStart (s : Cpu) : Val := s.mem.readSize .q (tableField s)
def indexValue (s : Cpu) : Val := s.mem.readSize .q s.regs.rsi
def usedAddress (s : Cpu) : Val := s.regs.rdi + (tableStart s + indexValue s * 456)
def flagsAddress (s : Cpu) : Val := usedAddress s + 8
def scoringAddress (s : Cpu) : Val := s.regs.rdi + 920
def used (s : Cpu) : Val := s.mem.readSize .q (usedAddress s)
def flags (s : Cpu) : Val := s.mem.readSize .q (flagsAddress s)
def scoring (s : Cpu) : Val := s.mem.readSize .q (scoringAddress s)
def resultOffset (s : Cpu) : Val := result (tableStart s) (indexValue s) (used s) (flags s) (scoring s)
def referenceMemory (s : Cpu) : Mem := s.mem.writeSize .q s.regs.rdx (resultOffset s)
def InWord (a base : Val) : Prop := ∃ i : Fin 8, a = base + BitVec.ofNat 64 i.val

def InState (s : Cpu) (a : Val) : Prop :=
  ∃ i < stateSize s, a = s.regs.rdi + BitVec.ofNat 64 i

structure Entry (base : Val) (s : Cpu) : Prop where
  loaded : ImageLoaded base s.mem
  running : s.ms = none
  pc : s.rip = base
  layout : TopicAt.Layout (stateSize s) (tableStart s).toNat (tableCount s)
  indexValid : (indexValue s).toNat < tableCount s
  stateSpan : s.regs.rdi.toNat + stateSize s ≤ 2^64
  stateCanonical : ∀ i < stateSize s, canonical (s.regs.rdi + BitVec.ofNat 64 i) = true
  indexSpan : s.regs.rsi.toNat + 8 ≤ 2^64
  outputSpan : s.regs.rdx.toNat + 8 ≤ 2^64
  aligned : s.regs.rdi.toNat % 8 = 0 ∧ s.regs.rsi.toNat % 8 = 0 ∧ s.regs.rdx.toNat % 8 = 0
  tableCanonical : ∀ i : Fin 8, canonical (tableField s + BitVec.ofNat 64 i.val) = true
  indexCanonical : ∀ i : Fin 8, canonical (s.regs.rsi + BitVec.ofNat 64 i.val) = true
  outputCanonical : ∀ i : Fin 8, canonical (s.regs.rdx + BitVec.ofNat 64 i.val) = true
  stackCanonical : ∀ i : Fin 8, canonical (s.regs.rsp + BitVec.ofNat 64 i.val) = true
  stackAligned : s.regs.rsp.toNat % 16 = 8
  disjoint : ∀ address, InWord address s.regs.rdx → ¬ (InState s address ∨ InWord address s.regs.rsi)
  outputSeparate : ∀ i : Fin 8, ∀ j : Fin 8,
    s.regs.rdx + BitVec.ofNat 64 i.val ≠ s.regs.rsp + BitVec.ofNat 64 j.val
  codeSeparate : ∀ i : Fin 8, ∀ j : Fin image.length,
    s.regs.rdx + BitVec.ofNat 64 i.val ≠ base + BitVec.ofNat 64 j.val
  returnCanonical : canonical (s.mem.readSize .q s.regs.rsp) = true
  returnOutside : ∀ off ∈ offsets, s.mem.readSize .q s.regs.rsp ≠ base + BitVec.ofNat 64 off

def path : List Nat := List.range 14

abbrev Access := Bool × Val × Nat
abbrev Event := Val × List Access

def eventAt (base input table usedAddr flagsAddr scoringAddr output stack : Val) (site : Nat) : Event :=
  (base + BitVec.ofNat 64 offsets[site]!, match site with
    | 0 => [(false, input, 8)]
    | 1 => [(false, table, 8)]
    | 5 => [(false, usedAddr, 8)]
    | 7 => [(false, flagsAddr, 8)]
    | 9 => [(false, scoringAddr, 8)]
    | 11 => [(true, output, 8)]
    | 13 => [(false, stack, 8)]
    | _ => [])

def observation (s : Cpu) (inst : Instr) : Event :=
  (s.rip, match inst.op with
    | .imulr size _ src _ | .bin .add size _ src =>
      YamuxHeader.X86_64.operandAccess false size s (s.rip + BitVec.ofNat 64 inst.len) src
    | .bin .cmp size dst _ | .bin .test size dst _ =>
      YamuxHeader.X86_64.operandAccess false size s (s.rip + BitVec.ofNat 64 inst.len) dst
    | _ => YamuxHeader.X86_64.candidateDataAccess inst s)

def callTrace (base : Val) (s : Cpu) : List Event :=
  path.map (eventAt base s.regs.rsi (tableField s) (usedAddress s) (flagsAddress s)
    (scoringAddress s) s.regs.rdx s.regs.rsp)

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

end Libp2p.Params.X86_64
