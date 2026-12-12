import Models.QStreamOfX86_64
import Models.YamuxHeaderX86_64Trace

namespace Libp2p.QStreamOf.X86_64
open X86
open QStreamBind (stateStartField stateCountField mapField)

abbrev Addr := Val

def inputAddr (s : Cpu) : Addr := s.regs.rsi
def outputAddr (s : Cpu) : Addr := s.regs.rdx
def stateAddr (s : Cpu) (offset : Nat) : Addr := s.regs.rdi + BitVec.ofNat 64 offset

def SpanApart (p : Addr) (n : Nat) (q : Addr) (m : Nat) : Prop :=
  ∀ i : Fin n, ∀ j : Fin m, p + BitVec.ofNat 64 i.val ≠ q + BitVec.ofNat 64 j.val

structure Entry (base : Addr) (s : Cpu) (q : Lookup) : Prop where
  loaded : ImageLoaded base s.mem
  running : s.ms = none
  pc : s.rip = base
  stateSpan : s.regs.rdi.toNat + q.extent ≤ 2^64
  inputSpan : (inputAddr s).toNat + 8 ≤ 2^64
  outputSpan : (outputAddr s).toNat + 8 ≤ 2^64
  stateAligned : s.regs.rdi.toNat % 8 = 0
  inputAligned : (inputAddr s).toNat % 8 = 0
  outputAligned : (outputAddr s).toNat % 8 = 0
  stackAligned : s.regs.rsp.toNat % 16 = 8
  stackCanonical : ∀ i : Fin 8, canonical (s.regs.rsp + BitVec.ofNat 64 i.val) = true
  returnCanonical : canonical (s.mem.readSize .q s.regs.rsp) = true
  missCanonical : canonical (base + 64#64) = true
  hitCanonical : canonical (base + 66#64) = true
  returnOutside : ∀ off ∈ offsets, s.mem.readSize .q s.regs.rsp ≠ base + BitVec.ofNat 64 off
  outputState : SpanApart (outputAddr s) 8 s.regs.rdi q.extent
  outputInput : SpanApart (outputAddr s) 8 (inputAddr s) 8
  outputStack : SpanApart (outputAddr s) 8 s.regs.rsp 8
  outputCode : SpanApart (outputAddr s) 8 base image.length
  stateCanonical : ∀ i < q.extent, canonical (stateAddr s i) = true
  inputCanonical : ∀ i : Fin 8, canonical (inputAddr s + BitVec.ofNat 64 i.val) = true
  outputCanonical : ∀ i : Fin 8, canonical (outputAddr s + BitVec.ofNat 64 i.val) = true
  handleWord : s.mem.readSize .q (inputAddr s) = q.handle
  countWord : s.mem.readSize .q (stateAddr s stateCountField) = BitVec.ofNat 64 q.geometry.count
  startWord : s.mem.readSize .q (stateAddr s stateStartField) = BitVec.ofNat 64 q.geometry.start
  mapWord : s.mem.readSize .q (stateAddr s mapField) = BitVec.ofNat 64 q.map
  indexWord : q.key < q.geometry.count → s.mem.readSize .d (stateAddr s q.mapWord) = q.index.setWidth 64
  liveWord : q.index.toNat < q.geometry.count →
    s.mem.readSize .d (stateAddr s (q.slot + liveField)) = q.live.setWidth 64
  idWord : q.index.toNat < q.geometry.count → q.live ≠ 0 →
    s.mem.readSize .q (stateAddr s (q.slot + idField)) = q.id

def referenceMemory (s : Cpu) (q : Lookup) : Mem :=
  s.mem.writeSize .q (outputAddr s) (BitVec.ofNat 64 q.result)

abbrev Access := Bool × Val × Nat
abbrev Event := Val × List Access

def eventAt (base : Val) (s : Cpu) (q : Lookup) (site : Nat) : Event :=
  (base + BitVec.ofNat 64 offsets[site]!, match site with
    | 0 => [(false, inputAddr s, 8)]
    | 2 => [(false, stateAddr s stateCountField, 8)]
    | 5 => [(false, stateAddr s mapField, 8)]
    | 7 => [(false, stateAddr s q.mapWord, 4)]
    | 11 => [(false, stateAddr s stateStartField, 8)]
    | 12 => [(false, stateAddr s (q.slot + liveField), 4)]
    | 14 => [(false, stateAddr s (q.slot + idField), 8)]
    | 17 => [(true, outputAddr s, 8)]
    | 19 => [(false, s.regs.rsp, 8)]
    | _ => [])

def observation (s : Cpu) (i : Instr) : Event :=
  (s.rip, match i.op with
  | .bin op size dst src =>
    let next := s.rip + BitVec.ofNat 64 i.len
    YamuxHeader.X86_64.operandAccess false size s next src ++
    YamuxHeader.X86_64.operandAccess (op != .cmp) size s next dst
  | _ => YamuxHeader.X86_64.candidateDataAccess i s)

def path (q : Lookup) : List Nat :=
  [0, 1, 2, 3, 4] ++
  (if q.key < q.geometry.count then
    [5, 6, 7, 8, 9] ++
    (if q.index.toNat < q.geometry.count then
      [10, 11, 12, 13] ++
      (if q.live ≠ 0 then [14, 15] ++ (if q.id = q.handle then [] else [16])
       else [16])
    else [16])
  else [16]) ++ [17, 18, 19]

def callTrace (base : Val) (s : Cpu) (q : Lookup) : List Event :=
  (path q).map (eventAt base s q)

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

end Libp2p.QStreamOf.X86_64
