import Models.TopicTidyX86_64
import Models.VarintLengthX86_64Trace
import Models.YamuxHeaderX86_64Trace
import Reference.TopicTidy

namespace Libp2p.TopicTidy.X86_64
open X86

def field (s : Cpu) (offset : Val) : Val := s.mem.readSize .q (s.regs.rdi + offset)

abbrev release (s : Cpu) : Prop := releases (field s 8) (field s 312) (field s 288) (field s 296)

def referenceMemory (s : Cpu) : Mem :=
  if field s 8 = 0 ∧ field s 312 = 0 ∧ field s 288 = 0 ∧ field s 296 = 0 then
    s.mem.writeSize .q s.regs.rdi 0
  else s.mem

def Protected (base : Val) (s : Cpu) (a : Val) : Prop :=
  InBytes a base image.length ∨ InBytes a s.regs.rdi 320 ∨ InBytes a s.regs.rsp 8

structure Entry (base : Val) (s : Cpu) : Prop where
  loaded : ImageLoaded base s.mem
  branchCanonical : canonical (base + 34) = true
  running : s.ms = none
  pc : s.rip = base
  codeExtent : base.toNat + image.length ≤ 2 ^ 64
  topicAligned : s.regs.rdi.toNat % 8 = 0
  topicExtent : s.regs.rdi.toNat + 320 ≤ 2 ^ 64
  topicCanonical : ∀ i : Fin 320, canonical (s.regs.rdi + BitVec.ofNat 64 i.val) = true
  usedOwned : ∀ i : Fin 8,
    let a := s.regs.rdi + BitVec.ofNat 64 i.val
    ¬ InBytes a base image.length ∧ ¬ InBytes a s.regs.rsp 8
  stackAligned : s.regs.rsp.toNat % 16 = 8
  stackExtent : s.regs.rsp.toNat + 8 < 2 ^ 64
  stackCanonical : ∀ i : Fin 8, canonical (s.regs.rsp + BitVec.ofNat 64 i.val) = true
  returnCanonical : canonical (s.mem.readSize .q s.regs.rsp) = true
  returnOutside : ∀ off ∈ offsets, s.mem.readSize .q s.regs.rsp ≠ base + BitVec.ofNat 64 off

def path (s : Cpu) : List Nat :=
  if field s 8 = 0 ∧ field s 312 = 0 ∧ field s 288 = 0 ∧ field s 296 = 0 then
    [0,1,2,3,4,5,6,7]
  else [0,1,2,3,4,6,7]

abbrev Access := Bool × Val × Nat
abbrev Event := Val × List Access

def eventAt (base topic stack : Val) (site : Nat) : Event :=
  (base + BitVec.ofNat 64 offsets[site]!, match site with
    | 0 => [(false, topic + 8, 8)]
    | 1 => [(false, topic + 312, 8)]
    | 2 => [(false, topic + 288, 8)]
    | 3 => [(false, topic + 296, 8)]
    | 5 => [(true, topic, 8)]
    | 7 => [(false, stack, 8)]
    | _ => [])

def observation (s : Cpu) (inst : Instr) : Event :=
  (s.rip, match inst.op with
    | .bin .or size _ src =>
      YamuxHeader.X86_64.operandAccess false size s (s.rip + BitVec.ofNat 64 inst.len) src
    | _ => YamuxHeader.X86_64.candidateDataAccess inst s)

def callTrace (base : Val) (s : Cpu) : List Event :=
  (path s).map (eventAt base s.regs.rdi s.regs.rsp)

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

end Libp2p.TopicTidy.X86_64
