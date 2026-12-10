import Models.ShellPollEventsX86_64
import Models.VarintLengthX86_64Trace
import Models.YamuxHeaderX86_64Trace
import Reference.ShellPollEvents

namespace Libp2p.ShellPollEvents.X86_64
open X86

def indexWord (s : Cpu) : Val := s.mem.readSize .q s.regs.rdi

def readAddress (layout : Layout) (s : Cpu) : Val :=
  address layout s.regs.rsi (indexWord s)

def referenceOutput (layout : Layout) (s : Cpu) : Val :=
  (reference ((s.mem.readSize .w (readAddress layout s)).setWidth 16)).2

structure Entry (layout : Layout) (base : Val) (s : Cpu) : Prop where
  loaded : ImageLoaded layout base s.mem
  running : s.ms = none
  pc : s.rip = base
  codeExtent : base.toNat + (image layout).length ≤ 2 ^ 64
  arrayBorrow : ArrayBorrow layout s.regs.rsi (indexWord s) s.regs.rdx
    (fun a => canonical a = true)
  indexAligned : s.regs.rdi.toNat % 8 = 0
  outputAligned : s.regs.rdx.toNat % 8 = 0
  stackAligned : s.regs.rsp.toNat % 16 = 8
  indexExtent : s.regs.rdi.toNat + 8 ≤ 2 ^ 64
  outputExtent : s.regs.rdx.toNat + 8 ≤ 2 ^ 64
  stackExtent : s.regs.rsp.toNat + 8 < 2 ^ 64
  indexCanonical : ∀ i < 8, canonical (s.regs.rdi + BitVec.ofNat 64 i) = true
  outputCanonical : ∀ i < 8, canonical (s.regs.rdx + BitVec.ofNat 64 i) = true
  stackCanonical : ∀ i < 8, canonical (s.regs.rsp + BitVec.ofNat 64 i) = true
  indexSeparate : ∀ i < 8, ∀ j < 8, s.regs.rdi + BitVec.ofNat 64 i ≠ s.regs.rdx + BitVec.ofNat 64 j
  codeSeparate : ∀ i < (image layout).length, ∀ j < 8,
    base + BitVec.ofNat 64 i ≠ s.regs.rdx + BitVec.ofNat 64 j
  returnSeparate : ∀ i < 8, ∀ j < 8, s.regs.rsp + BitVec.ofNat 64 i ≠ s.regs.rdx + BitVec.ofNat 64 j
  returnCanonical : canonical (s.mem.readSize .q s.regs.rsp) = true
  returnOutside : ∀ off ∈ offsets layout, s.mem.readSize .q s.regs.rsp ≠ base + BitVec.ofNat 64 off

def referenceMemory (layout : Layout) (s : Cpu) : Mem :=
  s.mem.writeSize .q s.regs.rdx (referenceOutput layout s)

def path : Layout → List Nat
  | .posix => [0, 1, 2, 3, 4]
  | .windows => [0, 1, 2, 3, 4, 5]

abbrev Access := Bool × Val × Nat
abbrev Event := Val × List Access

def eventAt (layout : Layout) (base input field result stack : Val) (site : Nat) : Event :=
  (base + BitVec.ofNat 64 (offsets layout)[site]!, match layout, site with
    | _, 0 => [(false, input, 8)]
    | .posix, 1 | .windows, 2 => [(false, field, 2)]
    | .posix, 2 | .windows, 3 => [(true, result, 8)]
    | .posix, 4 | .windows, 5 => [(false, stack, 8)]
    | _, _ => [])

def observation (s : Cpu) (inst : Instr) : Event :=
  (s.rip, match inst.op with
    | .movx _ _ width _ src =>
      YamuxHeader.X86_64.operandAccess false width s (s.rip + BitVec.ofNat 64 inst.len) src
    | _ => YamuxHeader.X86_64.candidateDataAccess inst s)

def callTrace (layout : Layout) (base : Val) (s : Cpu) : List Event :=
  (path layout).map (eventAt layout base s.regs.rdi (readAddress layout s) s.regs.rdx s.regs.rsp)

inductive Runs (layout : Layout) (base : Val) : Nat → Cpu → Cpu → Prop
  | refl (s : Cpu) : Runs layout base 0 s s
  | step {s final : Cpu} {i : Instr} {n : Nat} :
    s.ms = none → fetch layout base s = some i → Runs layout base n (step i s) final →
    Runs layout base (n + 1) s final

inductive ObservedStep (layout : Layout) (base : Val) : Cpu → Cpu → Event → Prop
  | exec {s : Cpu} (index : Fin (instructions layout).length) (running : s.ms = none)
      (fetched : fetch layout base s = some (instructions layout)[index.val]) :
      ObservedStep layout base s (step (instructions layout)[index.val] s) (observation s (instructions layout)[index.val])

inductive Retires (layout : Layout) (base : Val) : List Event → Cpu → Cpu → Prop
  | done (s : Cpu) : Retires layout base [] s s
  | next {event trace s t final} : ObservedStep layout base s t event →
      Retires layout base trace t final → Retires layout base (event :: trace) s final

inductive Interleaves (layout : Layout) (base : Val) : List Event → Cpu → Cpu → Prop
  | done (s : Cpu) : Interleaves layout base [] s s
  | cpu {event trace s t final} : ObservedStep layout base s t event →
      Interleaves layout base trace t final → Interleaves layout base (event :: trace) s final
  | peer {trace s final} (address : Val) (byte : BitVec 8) :
      Interleaves layout base trace {s with mem := s.mem.write address byte} final →
      Interleaves layout base trace s final

end Libp2p.ShellPollEvents.X86_64
