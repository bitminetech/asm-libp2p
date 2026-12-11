import Models.RoomX86_64
import Models.VarintLengthX86_64Trace
import Models.YamuxHeaderX86_64Trace
import Reference.Room

namespace Libp2p.Room.X86_64
open X86

def sizing (s : Cpu) : Sizing :=
  ⟨s.mem.readSize .q s.regs.rdi, s.mem.readSize .q (s.regs.rdi + 16), s.mem.readSize .q s.regs.rsi⟩

def referenceMemory (s : Cpu) : Mem :=
  s.mem.writeSize .q s.regs.rdx (reference (sizing s))

def Protected (base : Val) (s : Cpu) (a : Val) : Prop :=
  InBytes a base image.length ∨ InBytes a s.regs.rdi 24 ∨ InBytes a s.regs.rsi 8 ∨
    InBytes a s.regs.rdx 8 ∨ InBytes a s.regs.rsp 8

structure Entry (base : Val) (s : Cpu) : Prop where
  loaded : ImageLoaded base s.mem
  running : s.ms = none
  pc : s.rip = base
  codeExtent : base.toNat + image.length ≤ 2 ^ 64
  headerAligned : s.regs.rdi.toNat % 8 = 0
  reserveAligned : s.regs.rsi.toNat % 8 = 0
  outputAligned : s.regs.rdx.toNat % 8 = 0
  headerExtent : s.regs.rdi.toNat + 24 ≤ 2 ^ 64
  reserveExtent : s.regs.rsi.toNat + 8 ≤ 2 ^ 64
  outputExtent : s.regs.rdx.toNat + 8 ≤ 2 ^ 64
  headerCanonical : ∀ i : Fin 24, canonical (s.regs.rdi + BitVec.ofNat 64 i.val) = true
  reserveCanonical : ∀ i : Fin 8, canonical (s.regs.rsi + BitVec.ofNat 64 i.val) = true
  outputCanonical : ∀ i : Fin 8, canonical (s.regs.rdx + BitVec.ofNat 64 i.val) = true
  outputOwned : ∀ i : Fin 8,
    let a := s.regs.rdx + BitVec.ofNat 64 i.val
    ¬ InBytes a base image.length ∧ ¬ InBytes a s.regs.rdi 24 ∧ ¬ InBytes a s.regs.rsi 8 ∧ ¬ InBytes a s.regs.rsp 8
  stackAligned : s.regs.rsp.toNat % 16 = 8
  stackExtent : s.regs.rsp.toNat + 8 < 2 ^ 64
  stackCanonical : ∀ i : Fin 8, canonical (s.regs.rsp + BitVec.ofNat 64 i.val) = true
  returnCanonical : canonical (s.mem.readSize .q s.regs.rsp) = true
  returnOutside : ∀ off ∈ offsets, s.mem.readSize .q s.regs.rsp ≠ base + BitVec.ofNat 64 off

def path : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]

abbrev Access := Bool × Val × Nat
abbrev Event := Val × List Access

def eventAt (base input reserve output stack : Val) (site : Nat) : Event :=
  (base + BitVec.ofNat 64 offsets[site]!, match site with
    | 1 => [(false, input, 8)]
    | 4 => [(false, input + 16, 8)]
    | 6 => [(false, reserve, 8)]
    | 8 => [(true, output, 8)]
    | 10 => [(false, stack, 8)]
    | _ => [])

def observation (s : Cpu) (inst : Instr) : Event :=
  (s.rip, match inst.op with
    | .bin .sub size _ src =>
      YamuxHeader.X86_64.operandAccess false size s (s.rip + BitVec.ofNat 64 inst.len) src
    | _ => YamuxHeader.X86_64.candidateDataAccess inst s)

def callTrace (base : Val) (s : Cpu) : List Event :=
  path.map (eventAt base s.regs.rdi s.regs.rsi s.regs.rdx s.regs.rsp)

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

end Libp2p.Room.X86_64
