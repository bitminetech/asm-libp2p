import Models.ShellPollSetX86_64
import Models.VarintLengthX86_64Trace
import Models.YamuxHeaderX86_64Trace
import Reference.ShellPollSet

namespace Libp2p.ShellPollSet.X86_64
open X86

def indexWord (s : Cpu) : Val := s.mem.readSize .q s.regs.rdx

def record (layout : Layout) (s : Cpu) : Val :=
  baseAddress layout s.regs.rcx (indexWord s)

def socketSize : Layout → Size
  | .posix => .d
  | .windows => .q

def InBytes (a p : Val) (n : Nat) : Prop :=
  ∃ i : Fin n, a = p + BitVec.ofNat 64 i.val

def Protected (layout : Layout) (base : Val) (s : Cpu) (a : Val) : Prop :=
  InBytes a base (image layout).length ∨ InBytes a s.regs.rdi 8 ∨
  InBytes a s.regs.rsi 8 ∨ InBytes a s.regs.rdx 8 ∨
  InBytes a (record layout s) layout.stride ∨ InBytes a s.regs.rsp 8

structure Entry (layout : Layout) (base : Val) (s : Cpu) : Prop where
  loaded : ImageLoaded layout base s.mem
  running : s.ms = none
  pc : s.rip = base
  codeExtent : base.toNat + (image layout).length ≤ 2 ^ 64
  arrayBorrow : ArrayBorrow layout s.regs.rcx (indexWord s)
    (fun a => canonical a = true)
    (fun a => canonical a = true ∧ ¬ InBytes a base (image layout).length ∧
      ¬ InBytes a s.regs.rdi 8 ∧ ¬ InBytes a s.regs.rsi 8 ∧ ¬ InBytes a s.regs.rdx 8 ∧
      ¬ InBytes a s.regs.rsp 8)
  inputAligned : ∀ p ∈ [s.regs.rdi, s.regs.rsi, s.regs.rdx], p.toNat % 8 = 0
  inputExtent : ∀ p ∈ [s.regs.rdi, s.regs.rsi, s.regs.rdx], p.toNat + 8 ≤ 2 ^ 64
  inputCanonical : ∀ p ∈ [s.regs.rdi, s.regs.rsi, s.regs.rdx], ∀ i < 8,
    canonical (p + BitVec.ofNat 64 i) = true
  stackAligned : s.regs.rsp.toNat % 16 = 8
  stackExtent : s.regs.rsp.toNat + 8 < 2 ^ 64
  stackCanonical : ∀ i < 8, canonical (s.regs.rsp + BitVec.ofNat 64 i) = true
  returnCanonical : canonical (s.mem.readSize .q s.regs.rsp) = true
  returnOutside : ∀ off ∈ offsets layout, s.mem.readSize .q s.regs.rsp ≠ base + BitVec.ofNat 64 off

def socketValue (layout : Layout) (s : Cpu) : Val := Value.zext (socketSize layout) (s.mem.readSize (socketSize layout) s.regs.rdi)

def eventsValue (s : Cpu) : Val := Value.zext .w (s.mem.readSize .w s.regs.rsi)

def socketMemory (layout : Layout) (s : Cpu) : Mem :=
  s.mem.writeSize (socketSize layout) (record layout s) (socketValue layout s)

def eventMemory (layout : Layout) (s : Cpu) : Mem :=
  (socketMemory layout s).writeSize .w (eventsAddress layout (record layout s)) (eventsValue s)

def referenceMemory (layout : Layout) (s : Cpu) : Mem :=
  (eventMemory layout s).writeSize .w (reventsAddress layout (record layout s)) 0

def path : Layout → List Nat
  | .posix => [0, 1, 2, 3, 4, 5, 6, 7, 8]
  | .windows => [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]

abbrev Access := Bool × Val × Nat
abbrev Event := Val × List Access

def eventAt (layout : Layout) (base socket events index record stack : Val) (site : Nat) : Event :=
  (base + BitVec.ofNat 64 (offsets layout)[site]!, match layout, site with
    | _, 0 => [(false, index, 8)]
    | .posix, 2 | .windows, 3 => [(false, socket, socketWidth layout)]
    | .posix, 3 | .windows, 4 => [(true, record, socketWidth layout)]
    | .posix, 4 | .windows, 5 => [(false, events, 2)]
    | .posix, 5 | .windows, 6 => [(true, eventsAddress layout record, 2)]
    | .posix, 6 | .windows, 7 => [(true, reventsAddress layout record, 2)]
    | .posix, 8 | .windows, 9 => [(false, stack, 8)]
    | _, _ => [])

def observation (s : Cpu) (inst : Instr) : Event :=
  (s.rip, match inst.op with
    | .movx _ _ width _ src =>
      YamuxHeader.X86_64.operandAccess false width s (s.rip + BitVec.ofNat 64 inst.len) src
    | _ => YamuxHeader.X86_64.candidateDataAccess inst s)

def callTrace (layout : Layout) (base : Val) (s : Cpu) : List Event :=
  (path layout).map (eventAt layout base s.regs.rdi s.regs.rsi s.regs.rdx (record layout s) s.regs.rsp)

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

end Libp2p.ShellPollSet.X86_64
