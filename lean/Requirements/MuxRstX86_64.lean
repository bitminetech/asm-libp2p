import Models.MuxRstX86_64
import Models.YamuxHeaderX86_64Trace

namespace Libp2p.MuxRst.X86_64
open X86

abbrev Addr := Val

def inputAddr (s : Cpu) (offset : Nat) : Addr :=
  s.regs.rsi + BitVec.ofNat 64 offset

def stateAddr (s : Cpu) (offset : Nat) : Addr :=
  s.regs.rdi + BitVec.ofNat 64 offset

def slotAddr (s : Cpu) (count : Word) : Addr := stateAddr s (slotOffset count)

def SpanApart (p : Addr) (n : Nat) (q : Addr) (m : Nat) : Prop :=
  ∀ i : Fin n, ∀ j : Fin m, p + BitVec.ofNat 64 i.val ≠ q + BitVec.ofNat 64 j.val

structure Entry (base : Addr) (s : Cpu) (count : Word) (reset : ResetWord) : Prop where
  loaded : ImageLoaded base s.mem
  running : s.ms = none
  pc : s.rip = base
  stateSpan : (s.regs.rdi).toNat + queueBytes ≤ 2^64
  inputSpan : (s.regs.rsi).toNat + inputBytes ≤ 2^64
  stateAligned : (s.regs.rdi).toNat % wordAlignment = 0
  inputAligned : (s.regs.rsi).toNat % wordAlignment = 0
  stackAligned : s.regs.rsp.toNat % 16 = 8
  stackCanonical : ∀ i : Fin 8, canonical (s.regs.rsp + BitVec.ofNat 64 i.val) = true
  stackSeparate : SpanApart s.regs.rdi queueBytes s.regs.rsp 8
  returnCanonical : canonical (s.mem.readSize .q s.regs.rsp) = true
  skipCanonical : canonical (base + 21#64) = true
  returnOutside : ∀ off ∈ offsets, s.mem.readSize .q s.regs.rsp ≠ base + BitVec.ofNat 64 off
  inputSeparate : SpanApart (s.regs.rdi) queueBytes (s.regs.rsi) inputBytes
  codeSeparate : SpanApart (s.regs.rdi) queueBytes base image.length
  stateCanonical : ∀ i < queueBytes, canonical (stateAddr s i) = true
  inputCanonical : ∀ i < inputBytes, canonical (inputAddr s i) = true
  countWord : s.mem.readSize .q (stateAddr s 0) = count
  resetWord : s.mem.readSize .d (inputAddr s 0) = reset.setWidth 64

def referenceMemory (s : Cpu) (count : Word) (reset : ResetWord) : Mem :=
  if hasRoom count then
    (s.mem.writeSize .d (slotAddr s count) (reset.setWidth 64)).writeSize .q
      (stateAddr s 0) (nextCount count)
  else s.mem

abbrev Access := Bool × Val × Nat
abbrev Event := Val × List Access

def eventAt (base : Val) (s : Cpu) (count : Word) (site : Nat) : Event :=
  (base + BitVec.ofNat 64 offsets[site]!, match site with
    | 0 => [(false, stateAddr s 0, 8)]
    | 3 => [(false, inputAddr s 0, 4)]
    | 4 => [(true, slotAddr s count, 4)]
    | 6 => [(true, stateAddr s 0, 8)]
    | 8 => [(false, s.regs.rsp, 8)]
    | _ => [])

def observation (s : Cpu) (i : Instr) : Event :=
  (s.rip, match i.op with
  | .bin op size dst src =>
    let next := s.rip + BitVec.ofNat 64 i.len
    YamuxHeader.X86_64.operandAccess false size s next src ++
    YamuxHeader.X86_64.operandAccess (op != .cmp) size s next dst
  | _ => YamuxHeader.X86_64.candidateDataAccess i s)

def path (count : Word) : List Nat :=
  if hasRoom count then [0, 1, 2, 3, 4, 5, 6, 7, 8] else [0, 1, 2, 7, 8]

def callTrace (base : Val) (s : Cpu) (count : Word) : List Event :=
  (path count).map (eventAt base s count)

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

end Libp2p.MuxRst.X86_64
