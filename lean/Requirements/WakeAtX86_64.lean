import Models.WakeAtX86_64
import Models.YamuxHeaderX86_64Trace

namespace Libp2p.WakeAt.X86_64
open X86

def current (s : Cpu) : Val := s.mem.readSize .q s.regs.rdi
def proposed (s : Cpu) : Val := s.mem.readSize .q s.regs.rsi

def referenceMemory (s : Cpu) : Mem :=
  if proposed s < current s then s.mem.writeSize .q s.regs.rdi (deadline (current s) (proposed s))
  else s.mem

structure Entry (base : Val) (s : Cpu) : Prop where
  loaded : ImageLoaded base s.mem
  running : s.ms = none
  pc : s.rip = base
  currentAligned : s.regs.rdi.toNat % 8 = 0
  proposedAligned : s.regs.rsi.toNat % 8 = 0
  currentCanonical : ∀ i : Fin 8, canonical (s.regs.rdi + BitVec.ofNat 64 i.val) = true
  proposedCanonical : ∀ i : Fin 8, canonical (s.regs.rsi + BitVec.ofNat 64 i.val) = true
  stackCanonical : ∀ i : Fin 8, canonical (s.regs.rsp + BitVec.ofNat 64 i.val) = true
  stackAligned : s.regs.rsp.toNat % 16 = 8
  disjoint : ∀ address, InWord address s.regs.rdi → ¬ InWord address s.regs.rsi
  outputSeparate : ∀ i : Fin 8, ∀ j : Fin 8,
    s.regs.rdi + BitVec.ofNat 64 i.val ≠ s.regs.rsp + BitVec.ofNat 64 j.val
  codeSeparate : ∀ i : Fin 8, ∀ j : Fin image.length,
    s.regs.rdi + BitVec.ofNat 64 i.val ≠ base + BitVec.ofNat 64 j.val
  skipCanonical : canonical (base + 11) = true
  returnCanonical : canonical (s.mem.readSize .q s.regs.rsp) = true
  returnOutside : ∀ off ∈ offsets, s.mem.readSize .q s.regs.rsp ≠ base + BitVec.ofNat 64 off

def path (s : Cpu) : List Nat :=
  if proposed s < current s then [0, 1, 2, 3, 4, 5] else [0, 1, 2, 4, 5]

abbrev Access := Bool × Val × Nat
abbrev Event := Val × List Access

def eventAt (base input output stack : Val) (site : Nat) : Event :=
  (base + BitVec.ofNat 64 offsets[site]!, match site with
    | 0 => [(false, input, 8)]
    | 1 => [(false, output, 8)]
    | 3 => [(true, output, 8)]
    | 5 => [(false, stack, 8)]
    | _ => [])

def observation (s : Cpu) (inst : Instr) : Event :=
  (s.rip, match inst.op with
    | .bin .cmp size _ src =>
      YamuxHeader.X86_64.operandAccess false size s (s.rip + BitVec.ofNat 64 inst.len) src
    | _ => YamuxHeader.X86_64.candidateDataAccess inst s)

def callTrace (base : Val) (s : Cpu) : List Event :=
  (path s).map (eventAt base s.regs.rsi s.regs.rdi s.regs.rsp)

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

end Libp2p.WakeAt.X86_64
