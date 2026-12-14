import Models.BehaviourPenaltyX86_64
import Reference.BehaviourPenalty
import Models.YamuxHeaderX86_64Trace

namespace Libp2p.BehaviourPenalty.X86_64
open X86

def inputWord (s : Cpu) : Val := s.mem.readSize .q s.regs.rsi
def counterWord (s : Cpu) : Val := s.mem.readSize .q s.regs.rdi
def result (s : Cpu) := update .x86_64 (counterWord s) (inputWord s)
def referenceMemory (s : Cpu) : Mem := s.mem.writeSize .q s.regs.rdi (result s).1
def InWord (a base : Val) : Prop := ∃ i : Fin 8, a = base + BitVec.ofNat 64 i.val

structure Entry (base : Val) (s : Cpu) : Prop where
  loaded : ImageLoaded base s.mem
  running : s.ms = none
  pc : s.rip = base
  inputSpan : s.regs.rsi.toNat + 8 ≤ 2^64
  outputSpan : s.regs.rdi.toNat + 8 ≤ 2^64
  aligned : s.regs.rdi.toNat % 8 = 0 ∧ s.regs.rsi.toNat % 8 = 0
  inputCanonical : ∀ i : Fin 8, canonical (s.regs.rsi + BitVec.ofNat 64 i.val) = true
  outputCanonical : ∀ i : Fin 8, canonical (s.regs.rdi + BitVec.ofNat 64 i.val) = true
  stackCanonical : ∀ i : Fin 8, canonical (s.regs.rsp + BitVec.ofNat 64 i.val) = true
  stackAligned : s.regs.rsp.toNat % 16 = 8
  disjoint : ∀ address, InWord address s.regs.rsi → ¬ InWord address s.regs.rdi
  outputSeparate : ∀ i : Fin 8, ∀ j : Fin 8,
    s.regs.rdi + BitVec.ofNat 64 i.val ≠ s.regs.rsp + BitVec.ofNat 64 j.val
  codeSeparate : ∀ i : Fin 8, ∀ j : Fin image.length,
    s.regs.rdi + BitVec.ofNat 64 i.val ≠ base + BitVec.ofNat 64 j.val
  codeCanonical : ∀ off ∈ offsets, canonical (base + BitVec.ofNat 64 off) = true
  rounding : mxcsrRC s.mxcsr = 0
  gradual : s.mxcsr &&& 0x8040#32 = 0
  masked : (s.mxcsr >>> 7) &&& 0x3f#32 = 0x3f#32
  returnCanonical : canonical (s.mem.readSize .q s.regs.rsp) = true
  returnOutside : ∀ off ∈ offsets, s.mem.readSize .q s.regs.rsp ≠ base + BitVec.ofNat 64 off

def Preserved (s t : Cpu) : Prop :=
  (∀ r : GPR, r ∉ ([.rax, .rcx, .rsp] : List GPR) → t.regs.get r = s.regs.get r) ∧
  (∀ r : XmmReg, r ≠ .x0 → r ≠ .x1 → t.getXmm r = s.getXmm r) ∧
  t.fsBase = s.fsBase ∧ t.gsBase = s.gsBase ∧ t.mmx = s.mmx ∧ t.oracle.bits = s.oracle.bits

def path (count : Val) : List Nat :=
  if count.msb then [0, 1, 2, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]
  else [0, 1, 2, 3, 4, 11, 12, 13, 14, 15]

abbrev Access := Bool × Val × Nat
abbrev Event := Val × List Access

def eventAt (base input output stack : Val) (site : Nat) : Event :=
  (base + BitVec.ofNat 64 offsets[site]!, match site with
    | 0 => [(false, input, 8)]
    | 11 => [(false, output, 8)]
    | 13 => [(true, output, 8)]
    | 15 => [(false, stack, 8)]
    | _ => [])

def observation (s : Cpu) (inst : Instr) : Event :=
  let after := s.rip + BitVec.ofNat 64 inst.len
  (s.rip, match inst.op with
    | .vmovsld sz _ ea => [(false, ea.addr s after, sz.bytes)]
    | .vmovsst sz ea _ => [(true, ea.addr s after, sz.bytes)]
    | _ => YamuxHeader.X86_64.candidateDataAccess inst s)

def callTrace (base : Val) (s : Cpu) : List Event :=
  (path (inputWord s)).map (eventAt base s.regs.rsi s.regs.rdi s.regs.rsp)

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

end Libp2p.BehaviourPenalty.X86_64
