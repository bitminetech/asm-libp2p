import Models.McSentX86_64
import Models.YamuxHeaderX86_64Trace

namespace Libp2p.McSent.X86_64
open X86

def entryAddr (s : Cpu) : Val := s.regs.rdi
def queryAddr (s : Cpu) : Val := s.regs.rsi
def outAddr (s : Cpu) : Val := s.regs.rdx
def peerSlot (s : Cpu) : Val := s.mem.readSize .q (queryAddr s)
def limit (s : Cpu) : Val := s.mem.readSize .q (queryAddr s + 8)
def slotAddr (s : Cpu) : Val := counterPtr (entryAddr s) (peerSlot s)
def before (s : Cpu) : Val := s.mem.readSize .q (slotAddr s)
def sends (s : Cpu) : Prop := allowed (before s) (peerSlot s) (limit s)
instance (s : Cpu) : Decidable (sends s) := inferInstanceAs (Decidable (allowed _ _ _))
def returned (s : Cpu) : Val := s.mem.readSize .q s.regs.rsp
def stateAfter (s : Cpu) : Mem := if sends s then
    s.mem.writeSize .q (slotAddr s) (update (before s) (peerSlot s) (limit s)) else s.mem
def outValue (s : Cpu) : Val := result (before s) (peerSlot s) (limit s)
def finalMemory (s : Cpu) : Mem := (stateAfter s).writeSize .q (outAddr s) (outValue s)

def Contains (p : Val) (n : Nat) (a : Val) : Prop :=
  ∃ i : Fin n, a = p + BitVec.ofNat 64 i.val

def SpanApart (p : Val) (n : Nat) (q : Val) (m : Nat) : Prop :=
  ∀ i : Fin n, ∀ j : Fin m, p + BitVec.ofNat 64 i.val ≠ q + BitVec.ofNat 64 j.val

structure Entry (base : Val) (s : Cpu) (bytes peers : Nat) : Prop where
  loaded : ImageLoaded base s.mem
  running : s.ms = none
  pc : s.rip = base
  geometry : Geometry (entryAddr s) (queryAddr s) (outAddr s) (peerSlot s) bytes peers
  stackAligned : s.regs.rsp.toNat % 16 = 8
  stackCanonical : ∀ i : Fin 8, canonical (s.regs.rsp + BitVec.ofNat 64 i.val) = true
  stackSeparate : SpanApart (outAddr s) 8 s.regs.rsp 8
  stateStackSeparate : SpanApart (entryAddr s) bytes s.regs.rsp 8
  returnCanonical : canonical (returned s) = true
  skippedCanonical : canonical (base + 80#64) = true
  returnOutside : ∀ off ∈ offsets, returned s ≠ base + BitVec.ofNat 64 off
  inputSeparate : SpanApart (outAddr s) 8 (queryAddr s) queryBytes
  stateInputSeparate : SpanApart (entryAddr s) bytes (queryAddr s) queryBytes
  stateSeparate : SpanApart (outAddr s) 8 (entryAddr s) bytes
  codeSeparate : SpanApart (outAddr s) 8 base image.length
  stateCodeSeparate : SpanApart (entryAddr s) bytes base image.length
  stateCanonical : ∀ i < bytes, canonical (entryAddr s + BitVec.ofNat 64 i) = true
  inputCanonical : ∀ i < queryBytes, canonical (queryAddr s + BitVec.ofNat 64 i) = true
  resultCanonical : ∀ i < 8, canonical (outAddr s + BitVec.ofNat 64 i) = true

abbrev Access := Bool × Val × Nat
abbrev Event := Val × List Access

def eventAt (base : Val) (s : Cpu) (site : Nat) : Event :=
  (base + BitVec.ofNat 64 offsets[site]!, match site with
    | 0 => [(false, queryAddr s, 8)]
    | 1 => [(false, queryAddr s + 8, 8)]
    | 7 => [(false, slotAddr s, 8)]
    | 20 => [(true, slotAddr s, 8)]
    | 22 => [(true, outAddr s, 8)]
    | 24 => [(false, s.regs.rsp, 8)]
    | _ => [])

def observation (s : Cpu) (i : Instr) : Event :=
  (s.rip, match i.op with
  | .bin op size dst src =>
    let next := s.rip + BitVec.ofNat 64 i.len
    YamuxHeader.X86_64.operandAccess false size s next src ++
    YamuxHeader.X86_64.operandAccess (match op with | .cmp | .test => false | _ => true) size s next dst
  | _ => YamuxHeader.X86_64.candidateDataAccess i s)

def path (s : Cpu) : List Nat :=
  [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16] ++
    (if sends s then [17,18,19,20,21] else []) ++ [22,23,24]

def callTrace (base : Val) (s : Cpu) : List Event :=
  (path s).map (eventAt base s)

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

end Libp2p.McSent.X86_64
