import Models.QConnOfX86_64
import Models.YamuxHeaderX86_64Trace

namespace Libp2p.QConnOf.X86_64
open X86

abbrev Addr := Val

def inputAddr (s : Cpu) : Addr := s.regs.rsi
def resultAddr (s : Cpu) : Addr := s.regs.rdx

def stateAddr (s : Cpu) (offset : Nat) : Addr :=
  s.regs.rdi + BitVec.ofNat 64 offset

def SpanApart (p : Addr) (n : Nat) (q : Addr) (m : Nat) : Prop :=
  ∀ i : Fin n, ∀ j : Fin m, p + BitVec.ofNat 64 i.val ≠ q + BitVec.ofNat 64 j.val

structure Entry (base : Addr) (s : Cpu) (b : Lookup) : Prop where
  loaded : ImageLoaded base s.mem
  running : s.ms = none
  pc : s.rip = base
  stateSpan : (s.regs.rdi).toNat + b.extent ≤ 2^64
  inputSpan : (inputAddr s).toNat + argumentBytes ≤ 2^64
  resultSpan : (resultAddr s).toNat + resultBytes ≤ 2^64
  stateAligned : s.regs.rdi.toNat % 8 = 0
  inputAligned : (inputAddr s).toNat % 8 = 0
  resultAligned : (resultAddr s).toNat % 8 = 0
  stackAligned : s.regs.rsp.toNat % 16 = 8
  stackCanonical : ∀ i : Fin 8, canonical (s.regs.rsp + BitVec.ofNat 64 i.val) = true
  stackSeparate : SpanApart (resultAddr s) 8 s.regs.rsp 8
  returnCanonical : canonical (s.mem.readSize .q s.regs.rsp) = true
  missedCanonical : canonical (base + 81#64) = true
  matchedCanonical : canonical (base + 83#64) = true
  returnOutside : ∀ off ∈ offsets, s.mem.readSize .q s.regs.rsp ≠ base + BitVec.ofNat 64 off
  inputSeparate : SpanApart (resultAddr s) 8 (inputAddr s) argumentBytes
  stateSeparate : SpanApart (resultAddr s) 8 s.regs.rdi b.extent
  codeSeparate : SpanApart (resultAddr s) 8 base image.length
  stateCanonical : ∀ i < b.extent, canonical (stateAddr s i) = true
  inputCanonical : ∀ i < argumentBytes, canonical (inputAddr s + BitVec.ofNat 64 i) = true
  resultCanonical : ∀ i < resultBytes, canonical (resultAddr s + BitVec.ofNat 64 i) = true
  handleWord : s.mem.readSize .q (inputAddr s) = b.handle
  countWord : s.mem.readSize .q (stateAddr s Conn.stateCountField) = BitVec.ofNat 64 b.geometry.count
  startWord : s.mem.readSize .q (stateAddr s Conn.stateStartField) = BitVec.ofNat 64 b.geometry.start
  mapWord : s.mem.readSize .q (stateAddr s QConnBind.mapField) = BitVec.ofNat 64 b.map
  indexWord : b.inMap → s.mem.readSize .d (stateAddr s b.mapOffset) = (b.entry b.key).setWidth 64
  phaseWord : b.inMap → b.inRows →
    s.mem.readSize .d (stateAddr s (b.offset + phaseField)) = (b.phase b.index).setWidth 64
  flagsWord : b.inMap → b.inRows → b.active →
    s.mem.readSize .q (stateAddr s (b.offset + flagsField)) = b.flags b.index
  boundWord : b.inMap → b.inRows → b.active → b.quic →
    s.mem.readSize .q (stateAddr s (b.offset + QConnBind.handleInSlot)) = b.boundHandle b.index

def referenceMemory (s : Cpu) (b : Lookup) : Mem :=
  s.mem.writeSize .q (resultAddr s) (BitVec.ofNat 64 b.result)

abbrev Access := Bool × Val × Nat
abbrev Event := Val × List Access

def eventAt (base : Val) (s : Cpu) (b : Lookup) (site : Nat) : Event :=
  (base + BitVec.ofNat 64 offsets[site]!, match site with
    | 0 => [(false, inputAddr s, 8)]
    | 2 => [(false, stateAddr s Conn.stateCountField, 8)]
    | 5 => [(false, stateAddr s QConnBind.mapField, 8)]
    | 7 => [(false, stateAddr s b.mapOffset, 4)]
    | 11 => [(false, stateAddr s Conn.stateStartField, 8)]
    | 13 => [(false, stateAddr s (b.offset + phaseField), 4)]
    | 15 => [(false, stateAddr s (b.offset + flagsField), 8)]
    | 17 => [(false, stateAddr s (b.offset + QConnBind.handleInSlot), 8)]
    | 20 => [(true, resultAddr s, 8)]
    | 22 => [(false, s.regs.rsp, 8)]
    | _ => [])

def observation (s : Cpu) (i : Instr) : Event :=
  (s.rip, match i.op with
  | .bin op size dst src =>
    let next := s.rip + BitVec.ofNat 64 i.len
    YamuxHeader.X86_64.operandAccess false size s next src ++
    YamuxHeader.X86_64.operandAccess (match op with | .cmp | .test => false | _ => true) size s next dst
  | _ => YamuxHeader.X86_64.candidateDataAccess i s)

def path (b : Lookup) : List Nat :=
  b.path [4, 9, 14, 16, 18, 18] 19 [20, 21, 22]

def callTrace (base : Val) (s : Cpu) (b : Lookup) : List Event :=
  (path b).map (eventAt base s b)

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

end Libp2p.QConnOf.X86_64
