import Models.StreamConnX86_64
import Models.YamuxHeaderX86_64Trace

namespace Libp2p.StreamConn.X86_64
open X86

def tableField (s : Cpu) : Val := s.regs.rdi + BitVec.ofNat 64 connectionStartField
def stateSize (s : Cpu) : Nat := (s.mem.readSize .q s.regs.rdi).toNat
def tableCount (s : Cpu) : Nat := (s.mem.readSize .q (tableField s + 8)).toNat
def tableStart (s : Cpu) : Val := s.mem.readSize .q (tableField s)
def inputOffset (s : Cpu) : Val := s.mem.readSize .q s.regs.rsi
def ownerAddress (s : Cpu) : Val := s.regs.rdi + inputOffset s + 8
def indexValue (s : Cpu) : Val := s.mem.readSize .q (ownerAddress s)
def streamStart (s : Cpu) : Nat :=
  (s.mem.readSize .q (s.regs.rdi + BitVec.ofNat 64 streamStartField)).toNat
def streamCount (s : Cpu) : Nat :=
  (s.mem.readSize .q (s.regs.rdi + BitVec.ofNat 64 streamCountField)).toNat
def resultOffset (s : Cpu) : Val :=
  BitVec.ofNat 64 (slotOffset (tableStart s).toNat connectionStride (indexValue s).toNat)
def referenceMemory (s : Cpu) : Mem := s.mem.writeSize .q s.regs.rdx (resultOffset s)
def InWord (a base : Val) : Prop := ∃ i : Fin 8, a = base + BitVec.ofNat 64 i.val

def InState (s : Cpu) (a : Val) : Prop :=
  ∃ i < stateSize s, a = s.regs.rdi + BitVec.ofNat 64 i

structure Entry (base : Val) (s : Cpu) : Prop where
  loaded : ImageLoaded base s.mem
  running : s.ms = none
  pc : s.rip = base
  layout : Table (stateSize s) (tableStart s).toNat (tableCount s) connectionStride maxConnections
  streamLayout : Table (stateSize s) (streamStart s) (streamCount s) streamStride maxStreams
  streamRecord : ∃ i < streamCount s, (inputOffset s).toNat = slotOffset (streamStart s) streamStride i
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

def path : List Nat := [0, 1, 2, 3, 4, 5, 6]

abbrev Access := Bool × Val × Nat
abbrev Event := Val × List Access

def eventAt (base input owner table output stack : Val) (site : Nat) : Event :=
  (base + BitVec.ofNat 64 offsets[site]!, match site with
    | 0 => [(false, input, 8)]
    | 2 => [(false, owner, 8)]
    | 3 => [(false, table, 8)]
    | 4 => [(true, output, 8)]
    | 6 => [(false, stack, 8)]
    | _ => [])

def observation (s : Cpu) (inst : Instr) : Event :=
  (s.rip, match inst.op with
    | .imulr size _ src _ | .bin .add size _ src =>
      YamuxHeader.X86_64.operandAccess false size s (s.rip + BitVec.ofNat 64 inst.len) src
    | _ => YamuxHeader.X86_64.candidateDataAccess inst s)

def callTrace (base : Val) (s : Cpu) : List Event :=
  path.map (eventAt base s.regs.rsi (ownerAddress s) (tableField s) s.regs.rdx s.regs.rsp)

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

end Libp2p.StreamConn.X86_64
