import Models.SeenArgsKeepX86_64
import Models.VarintLengthX86_64Trace
import Models.YamuxHeaderX86_64Trace
import Reference.SeenArgsKeep

namespace Libp2p.SeenArgsKeep.X86_64
open X86

def header (s : Cpu) : Header :=
  ⟨s.mem.readSize .q s.regs.rdi, s.mem.readSize .q (s.regs.rdi + 8)⟩

def offsetMemory (s : Cpu) : Mem :=
  s.mem.writeSize .q s.regs.rsi (reference (header s)).indexOffset

def referenceMemory (s : Cpu) : Mem :=
  (offsetMemory s).writeSize .q (s.regs.rsi + 8) (reference (header s)).slots

def Protected (base : Val) (s : Cpu) (a : Val) : Prop :=
  InBytes a base image.length ∨ InBytes a s.regs.rdi 16 ∨ InBytes a s.regs.rsi 16 ∨ InBytes a s.regs.rsp 8

structure Entry (base : Val) (s : Cpu) : Prop where
  loaded : ImageLoaded base s.mem
  running : s.ms = none
  pc : s.rip = base
  codeExtent : base.toNat + image.length ≤ 2 ^ 64
  headerAligned : s.regs.rdi.toNat % 8 = 0
  outputAligned : s.regs.rsi.toNat % 8 = 0
  headerExtent : s.regs.rdi.toNat + 16 ≤ 2 ^ 64
  outputExtent : s.regs.rsi.toNat + 16 ≤ 2 ^ 64
  headerCanonical : ∀ i : Fin 16, canonical (s.regs.rdi + BitVec.ofNat 64 i.val) = true
  outputCanonical : ∀ i : Fin 16, canonical (s.regs.rsi + BitVec.ofNat 64 i.val) = true
  outputOwned : ∀ i : Fin 16,
    let a := s.regs.rsi + BitVec.ofNat 64 i.val
    ¬ InBytes a base image.length ∧ ¬ InBytes a s.regs.rdi 16 ∧ ¬ InBytes a s.regs.rsp 8
  stackAligned : s.regs.rsp.toNat % 16 = 8
  stackExtent : s.regs.rsp.toNat + 8 < 2 ^ 64
  stackCanonical : ∀ i : Fin 8, canonical (s.regs.rsp + BitVec.ofNat 64 i.val) = true
  returnCanonical : canonical (s.mem.readSize .q s.regs.rsp) = true
  returnOutside : ∀ off ∈ offsets, s.mem.readSize .q s.regs.rsp ≠ base + BitVec.ofNat 64 off

def path : List Nat := [0, 1, 2, 3, 4, 5, 6]

abbrev Access := Bool × Val × Nat
abbrev Event := Val × List Access

def eventAt (base input output stack : Val) (site : Nat) : Event :=
  (base + BitVec.ofNat 64 offsets[site]!, match site with
    | 0 => [(false, input + 8, 8)]
    | 1 => [(false, input, 8)]
    | 3 => [(true, output, 8)]
    | 4 => [(true, output + 8, 8)]
    | 6 => [(false, stack, 8)]
    | _ => [])

def observation (s : Cpu) (inst : Instr) : Event :=
  (s.rip, YamuxHeader.X86_64.candidateDataAccess inst s)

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

end Libp2p.SeenArgsKeep.X86_64
