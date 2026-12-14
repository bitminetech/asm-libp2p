import Models.ShellLayoutX86_64
import Models.VarintLengthX86_64Trace
import Models.YamuxHeaderX86_64Trace
import Reference.ShellLayout

namespace Libp2p.ShellLayout.X86_64
open X86

structure Entry (base : Val) (s : Cpu) : Prop where
  loaded : ImageLoaded base s.mem
  running : s.ms = none
  pc : s.rip = base
  codeExtent : base.toNat + image.length ≤ 2 ^ 64
  failureTarget : canonical (base + 105#64) = true
  inputAligned : s.regs.rdi.toNat % 8 = 0
  outputAligned : s.regs.rsi.toNat % 8 = 0
  stackAligned : s.regs.rsp.toNat % 16 = 8
  inputExtent : s.regs.rdi.toNat + 16 ≤ 2 ^ 64
  outputExtent : s.regs.rsi.toNat + 48 ≤ 2 ^ 64
  stackExtent : s.regs.rsp.toNat + 8 < 2 ^ 64
  inputCanonical : ∀ i < 16, canonical (s.regs.rdi + BitVec.ofNat 64 i) = true
  outputCanonical : ∀ i < 48, canonical (s.regs.rsi + BitVec.ofNat 64 i) = true
  stackCanonical : ∀ i < 8, canonical (s.regs.rsp + BitVec.ofNat 64 i) = true
  inputSeparate : ∀ i < 16, ∀ j < 48,
    s.regs.rdi + BitVec.ofNat 64 i ≠ s.regs.rsi + BitVec.ofNat 64 j
  codeSeparate : ∀ i < image.length, ∀ j < 48,
    base + BitVec.ofNat 64 i ≠ s.regs.rsi + BitVec.ofNat 64 j
  returnSeparate : ∀ i < 8, ∀ j < 48,
    s.regs.rsp + BitVec.ofNat 64 i ≠ s.regs.rsi + BitVec.ofNat 64 j
  returnCanonical : canonical (s.mem.readSize .q s.regs.rsp) = true
  returnOutside : ∀ off ∈ offsets, s.mem.readSize .q s.regs.rsp ≠ base + BitVec.ofNat 64 off

def params (s : Cpu) : Params :=
  ⟨s.mem.readSize .q (s.regs.get .rdi), s.mem.readSize .q (s.regs.get .rdi + 8#64)⟩

def writeLayout (m : Mem) (a : BitVec 64) (p : Params) (size : Nat) : Mem :=
  let m := m.writeSize .q a (BitVec.ofNat 64 size)
  let m := m.writeSize .q (a + 8#64) p.capacity
  let m := m.writeSize .q (a + 16#64) (rounded p)
  let m := m.writeSize .q (a + 24#64) (stride p)
  let m := m.writeSize .q (a + 32#64) pollOffset
  m.writeSize .q (a + 40#64) (entriesOffset p)

def Field (a p : BitVec 64) : Prop :=
  p = a ∨ p = a + 8#64 ∨ p = a + 16#64 ∨ p = a + 24#64 ∨ p = a + 32#64 ∨ p = a + 40#64

def referenceMemory (s : Cpu) : Mem :=
  match reference (params s) with
  | .ok size => writeLayout s.mem s.regs.rsi (params s) size
  | .invalidConfig => s.mem

def path (p : Params) : List Nat :=
  if p.capacity = 0#64 then [0, 1, 2, 3, 28, 29]
  else if 65536 < p.capacity.toNat then [0, 1, 2, 3, 4, 5, 28, 29]
  else if p.buffer.toNat < 4096 then [0, 1, 2, 3, 4, 5, 6, 7, 28, 29]
  else if 1073741824 < p.buffer.toNat then List.range 10 ++ [28, 29]
  else List.range 28

abbrev Access := Bool × Val × Nat
abbrev Event := Val × List Access

def eventAt (base input output stack : Val) (index : Nat) : Event :=
  (base + BitVec.ofNat 64 offsets[index]!, match index with
    | 0 => [(false, input, 8)]
    | 1 => [(false, input + 8, 8)]
    | 20 => [(true, output, 8)]
    | 21 => [(true, output + 8, 8)]
    | 22 => [(true, output + 16, 8)]
    | 23 => [(true, output + 24, 8)]
    | 24 => [(true, output + 32, 8)]
    | 25 => [(true, output + 40, 8)]
    | 27 | 29 => [(false, stack, 8)]
    | _ => [])

def observation (s : Cpu) (inst : Instr) : Event :=
  (s.rip, YamuxHeader.X86_64.candidateDataAccess inst s)

def callTrace (base : Val) (s : Cpu) : List Event :=
  (path (params s)).map (eventAt base (s.regs.get .rdi) (s.regs.get .rsi) (s.regs.get .rsp))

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

end Libp2p.ShellLayout.X86_64
