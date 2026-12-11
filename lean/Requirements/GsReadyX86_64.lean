import Models.GsReadyX86_64
import Models.VarintLengthX86_64Trace
import Models.YamuxHeaderX86_64Trace
import Reference.GsReady

namespace Libp2p.GsReady.X86_64
open X86

def peerState (s : Cpu) : BitVec 32 := (s.mem.readSize .d (s.regs.rdi + 4)).setWidth 32
def peerFlags (s : Cpu) : BitVec 64 := s.mem.readSize .q (s.regs.rdi + 72)
def peerStream (s : Cpu) : BitVec 64 := s.mem.readSize .q (s.regs.rdi + 80)
def result (s : Cpu) : BitVec 64 := reference (peerState s) (peerFlags s) (peerStream s)
def accessClass (s : Cpu) : Nat := readClass (peerState s) (peerFlags s)

def referenceMemory (s : Cpu) : Mem := s.mem.writeSize .q s.regs.rsi (result s)

def Protected (base : Val) (s : Cpu) (a : Val) : Prop :=
  InBytes a base image.length ∨ InBytes a s.regs.rdi 88 ∨ InBytes a s.regs.rsi 8 ∨ InBytes a s.regs.rsp 8

structure Entry (base : Val) (s : Cpu) : Prop where
  loaded : ImageLoaded base s.mem
  branchCanonical : canonical (base + 26) = true
  running : s.ms = none
  pc : s.rip = base
  codeExtent : base.toNat + image.length ≤ 2 ^ 64
  peerAligned : s.regs.rdi.toNat % 8 = 0
  outputAligned : s.regs.rsi.toNat % 8 = 0
  peerExtent : s.regs.rdi.toNat + 88 ≤ 2 ^ 64
  outputExtent : s.regs.rsi.toNat + 8 ≤ 2 ^ 64
  peerCanonical : ∀ i : Fin 88, canonical (s.regs.rdi + BitVec.ofNat 64 i.val) = true
  outputCanonical : ∀ i : Fin 8, canonical (s.regs.rsi + BitVec.ofNat 64 i.val) = true
  outputOwned : ∀ i : Fin 8,
    let a := s.regs.rsi + BitVec.ofNat 64 i.val
    ¬ InBytes a base image.length ∧ ¬ InBytes a s.regs.rdi 88 ∧ ¬ InBytes a s.regs.rsp 8
  stackAligned : s.regs.rsp.toNat % 16 = 8
  stackExtent : s.regs.rsp.toNat + 8 < 2 ^ 64
  stackCanonical : ∀ i : Fin 8, canonical (s.regs.rsp + BitVec.ofNat 64 i.val) = true
  returnCanonical : canonical (s.mem.readSize .q s.regs.rsp) = true
  returnOutside : ∀ off ∈ offsets, s.mem.readSize .q s.regs.rsp ≠ base + BitVec.ofNat 64 off

def pathOf (accessClass : Nat) : List Nat :=
  match accessClass with
  | 0 => [0, 1, 2, 7, 8, 9]
  | 1 => [0, 1, 2, 3, 4, 7, 8, 9]
  | _ => [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]

def path (s : Cpu) : List Nat := pathOf (accessClass s)

abbrev Access := Bool × Val × Nat
abbrev Event := Val × List Access

def eventAt (base input output stack : Val) (site : Nat) : Event :=
  (base + BitVec.ofNat 64 offsets[site]!, match site with
    | 1 => [(false, input + 4, 4)]
    | 3 => [(false, input + 72, 8)]
    | 5 => [(false, input + 80, 8)]
    | 7 => [(true, output, 8)]
    | 9 => [(false, stack, 8)]
    | _ => [])

def observation (s : Cpu) (inst : Instr) : Event :=
  (s.rip, match inst.op with
    | .bin .cmp size dst _ | .bin .test size dst _ =>
      YamuxHeader.X86_64.operandAccess false size s (s.rip + BitVec.ofNat 64 inst.len) dst
    | _ => YamuxHeader.X86_64.candidateDataAccess inst s)

def callTrace (base : Val) (s : Cpu) : List Event :=
  (path s).map (eventAt base s.regs.rdi s.regs.rsi s.regs.rsp)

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

end Libp2p.GsReady.X86_64
