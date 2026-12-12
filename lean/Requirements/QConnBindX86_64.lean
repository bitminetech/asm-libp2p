import Models.QConnBindX86_64
import Models.YamuxHeaderX86_64Trace

namespace Libp2p.QConnBind.X86_64
open X86

abbrev Addr := Val

def inputAddr (s : Cpu) (offset : Nat) : Addr :=
  s.regs.rsi + BitVec.ofNat 64 offset

def stateAddr (s : Cpu) (offset : Nat) : Addr :=
  s.regs.rdi + BitVec.ofNat 64 offset

def handleAddr (s : Cpu) (b : Binding) : Addr :=
  stateAddr s (handleOffset b.geometry b.index)

def mapAddr (s : Cpu) (b : Binding) : Addr :=
  stateAddr s (mapOffset b.map b.handle)

def SpanApart (p : Addr) (n : Nat) (q : Addr) (m : Nat) : Prop :=
  ∀ i : Fin n, ∀ j : Fin m, p + BitVec.ofNat 64 i.val ≠ q + BitVec.ofNat 64 j.val

structure Entry (base : Addr) (s : Cpu) (b : Binding) : Prop where
  loaded : ImageLoaded base s.mem
  running : s.ms = none
  pc : s.rip = base
  stateSpan : (s.regs.rdi).toNat + b.extent ≤ 2^64
  inputSpan : (s.regs.rsi).toNat + bindingBytes ≤ 2^64
  stateAligned : (s.regs.rdi).toNat % wordAlignment = 0
  inputAligned : (s.regs.rsi).toNat % wordAlignment = 0
  stackAligned : s.regs.rsp.toNat % 16 = 8
  stackCanonical : ∀ i : Fin 8, canonical (s.regs.rsp + BitVec.ofNat 64 i.val) = true
  stackSeparate : SpanApart s.regs.rdi b.extent s.regs.rsp 8
  returnCanonical : canonical (s.mem.readSize .q s.regs.rsp) = true
  skipCanonical : canonical (base + 56#64) = true
  returnOutside : ∀ off ∈ offsets, s.mem.readSize .q s.regs.rsp ≠ base + BitVec.ofNat 64 off
  inputSeparate : SpanApart (s.regs.rdi) b.extent (s.regs.rsi) bindingBytes
  codeSeparate : SpanApart (s.regs.rdi) b.extent base image.length
  stateCanonical : ∀ i < b.extent, canonical (stateAddr s i) = true
  inputCanonical : ∀ i < bindingBytes, canonical (inputAddr s i) = true
  handleWord : s.mem.readSize .q (inputAddr s handleField) = b.handle
  slotWord : s.mem.readSize .q (inputAddr s slotField) = BitVec.ofNat 64 b.slot
  countWord : s.mem.readSize .q (stateAddr s Conn.stateCountField) = BitVec.ofNat 64 b.geometry.count
  startWord : s.mem.readSize .q (stateAddr s Conn.stateStartField) = BitVec.ofNat 64 b.geometry.start
  mapWord : s.mem.readSize .q (stateAddr s mapField) = BitVec.ofNat 64 b.map
def referenceMemory (s : Cpu) (b : Binding) : Mem :=
  let updated := s.mem.writeSize .q (handleAddr s b) b.handle
  match mapUpdate b.geometry b.map b.index b.handle with
  | none => updated
  | some (offset, index) => updated.writeSize .d (stateAddr s offset) (index.setWidth 64)

abbrev Access := Bool × Val × Nat
abbrev Event := Val × List Access

def eventAt (base : Val) (s : Cpu) (b : Binding) (site : Nat) : Event :=
  (base + BitVec.ofNat 64 offsets[site]!, match site with
    | 0 => [(false, inputAddr s handleField, 8)]
    | 1 => [(false, inputAddr s slotField, 8)]
    | 2 => [(true, handleAddr s b, 8)]
    | 4 => [(false, stateAddr s Conn.stateCountField, 8)]
    | 6 => [(false, stateAddr s Conn.stateStartField, 8)]
    | 9 => [(false, stateAddr s mapField, 8)]
    | 11 => [(true, mapAddr s b, 4)]
    | 13 => [(false, s.regs.rsp, 8)]
    | _ => [])

def observation (s : Cpu) (i : Instr) : Event :=
  (s.rip, match i.op with
  | .bin op size dst src =>
    let next := s.rip + BitVec.ofNat 64 i.len
    YamuxHeader.X86_64.operandAccess false size s next src ++
    YamuxHeader.X86_64.operandAccess (op != .cmp) size s next dst
  | _ => YamuxHeader.X86_64.candidateDataAccess i s)

def path (b : Binding) : List Nat :=
  List.range 6 ++ (if b.writesMap then List.range' 6 6 else []) ++ [12, 13]

def callTrace (base : Val) (s : Cpu) (b : Binding) : List Event :=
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

end Libp2p.QConnBind.X86_64
