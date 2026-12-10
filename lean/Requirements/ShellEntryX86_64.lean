import Models.ShellEntryX86_64
import Models.VarintLengthX86_64Trace
import Models.YamuxHeaderX86_64Trace
import Reference.ShellEntry

namespace Libp2p.ShellEntry.X86_64
open X86

def params (s : Cpu) : ShellSize.Params :=
  ⟨s.mem.readSize .q (s.regs.rdi + 8), s.mem.readSize .q (s.regs.rdi + 16)⟩

def handle (s : Cpu) : Val := s.mem.readSize .q s.regs.rsi

def output (s : Cpu) : Val := (reference (params s) (handle s)).2

structure Entry (base : Val) (s : Cpu) : Prop where
  loaded : ImageLoaded base s.mem
  running : s.ms = none
  pc : s.rip = base
  codeExtent : base.toNat + image.length ≤ 2 ^ 64
  absentTarget : canonical (base + 31#64) = true
  validLayout : ShellSize.valid (params s)
  contextExtent : s.regs.rdi.toNat +
    ShellSize.contextBytes (params s).capacity.toNat (params s).buffer.toNat ≤ 2 ^ 64
  strideStored : s.mem.readSize .q (s.regs.rdi + 24) =
    BitVec.ofNat 64 (stride (params s).buffer.toNat)
  entriesStored : s.mem.readSize .q (s.regs.rdi + 88) =
    BitVec.ofNat 64 (entries (params s).capacity.toNat)
  contextAligned : s.regs.rdi.toNat % 8 = 0
  handleAligned : s.regs.rsi.toNat % 8 = 0
  outputAligned : s.regs.rdx.toNat % 8 = 0
  stackAligned : s.regs.rsp.toNat % 16 = 8
  handleExtent : s.regs.rsi.toNat + 8 ≤ 2 ^ 64
  outputExtent : s.regs.rdx.toNat + 8 ≤ 2 ^ 64
  stackExtent : s.regs.rsp.toNat + 8 < 2 ^ 64
  contextCanonical : ∀ i < ShellSize.contextBytes (params s).capacity.toNat (params s).buffer.toNat,
    canonical (s.regs.rdi + BitVec.ofNat 64 i) = true
  handleCanonical : ∀ i < 8, canonical (s.regs.rsi + BitVec.ofNat 64 i) = true
  outputCanonical : ∀ i < 8, canonical (s.regs.rdx + BitVec.ofNat 64 i) = true
  stackCanonical : ∀ i < 8, canonical (s.regs.rsp + BitVec.ofNat 64 i) = true
  contextSeparate : ∀ i < ShellSize.contextBytes (params s).capacity.toNat (params s).buffer.toNat, ∀ j < 8,
    s.regs.rdi + BitVec.ofNat 64 i ≠ s.regs.rdx + BitVec.ofNat 64 j
  handleSeparate : ∀ i < 8, ∀ j < 8, s.regs.rsi + BitVec.ofNat 64 i ≠ s.regs.rdx + BitVec.ofNat 64 j
  codeSeparate : ∀ i < image.length, ∀ j < 8,
    base + BitVec.ofNat 64 i ≠ s.regs.rdx + BitVec.ofNat 64 j
  returnSeparate : ∀ i < 8, ∀ j < 8, s.regs.rsp + BitVec.ofNat 64 i ≠ s.regs.rdx + BitVec.ofNat 64 j
  returnCanonical : canonical (s.mem.readSize .q s.regs.rsp) = true
  returnOutside : ∀ off ∈ offsets, s.mem.readSize .q s.regs.rsp ≠ base + BitVec.ofNat 64 off

def referenceMemory (s : Cpu) : Mem := s.mem.writeSize .q s.regs.rdx (output s)

def path (s : Cpu) : List Nat :=
  if index (handle s) < (params s).capacity.toNat then List.range 13
  else [0, 1, 2, 3, 4, 5, 10, 11, 12]

abbrev Access := Bool × Val × Nat
abbrev Event := Val × List Access

def eventAt (base context input output stack : Val) (site : Nat) : Event :=
  (base + BitVec.ofNat 64 offsets[site]!, match site with
    | 0 => [(false, input, 8)]
    | 3 => [(false, context + 8, 8)]
    | 6 => [(false, context + 24, 8)]
    | 8 => [(false, context + 88, 8)]
    | 10 => [(true, output, 8)]
    | 12 => [(false, stack, 8)]
    | _ => [])

def observation (s : Cpu) (inst : Instr) : Event :=
  (s.rip, YamuxHeader.X86_64.candidateDataAccess inst s)

def callTrace (base : Val) (s : Cpu) : List Event :=
  (path s).map (eventAt base s.regs.rdi s.regs.rsi s.regs.rdx s.regs.rsp)

inductive Runs (base : Val) : Nat → Cpu → Cpu → Prop
  | refl (s : Cpu) : Runs base 0 s s
  | step {s final : Cpu} {i : Instr} {n : Nat} :
    s.ms = none → fetch base s = some i → Runs base n (step i s) final →
    Runs base (n + 1) s final

inductive ObservedStep (base : Val) : Cpu → Cpu → Event → Prop
  | exec {s : Cpu} (index : Fin instructions.length) (running : s.ms = none)
      (fetched : fetch base s = some instructions[index.val]) :
      ObservedStep base s (step instructions[index.val] s) (observation s instructions[index.val])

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

end Libp2p.ShellEntry.X86_64
