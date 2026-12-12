import Models.CheckAddrX86_64
import Models.YamuxHeaderX86_64Trace

namespace Libp2p.CheckAddr.X86_64
open X86

def field (s : Cpu) (offset : Nat) : Val := s.regs.rdi + BitVec.ofNat 64 offset
def familyWord (s : Cpu) : Val := s.mem.readSize .q (field s familyOffset)
def portWord (s : Cpu) : Val := s.mem.readSize .q (field s portOffset)
def referenceStatus (s : Cpu) : Val := status (familyWord s) (portWord s)

def InWord (a base : Val) : Prop := ∃ i : Fin 8, a = base + BitVec.ofNat 64 i.val
def InAddress (s : Cpu) (a : Val) : Prop := ∃ i < addressBytes, a = field s i

structure Entry (base : Val) (s : Cpu) : Prop where
  loaded : ImageLoaded base s.mem
  running : s.ms = none
  pc : s.rip = base
  addressSpan : s.regs.rdi.toNat + addressBytes ≤ 2^64
  addressCanonical : ∀ i < addressBytes, canonical (field s i) = true
  aligned : s.regs.rdi.toNat % alignment = 0
  stackCanonical : ∀ i : Fin 8, canonical (s.regs.rsp + BitVec.ofNat 64 i.val) = true
  stackAligned : s.regs.rsp.toNat % 16 = 8
  returnCanonical : canonical (s.mem.readSize .q s.regs.rsp) = true
  returnOutside : ∀ off ∈ offsets, s.mem.readSize .q s.regs.rsp ≠ base + BitVec.ofNat 64 off

def path : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]

abbrev Access := Bool × Val × Nat
abbrev Event := Val × List Access

def eventAt (base address stack : Val) (site : Nat) : Event :=
  (base + BitVec.ofNat 64 offsets[site]!, match site with
    | 0 => [(false, address, 8)]
    | 1 => [(false, address + 8#64, 8)]
    | 9 => [(false, stack, 8)]
    | _ => [])

def observation (s : Cpu) (i : Instr) : Event :=
  (s.rip, YamuxHeader.X86_64.candidateDataAccess i s)

def callTrace (base : Val) (s : Cpu) : List Event :=
  path.map (eventAt base s.regs.rdi s.regs.rsp)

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

end Libp2p.CheckAddr.X86_64
