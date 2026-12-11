import Requirements.ShellSockaddrARM64
import Proofs.Baseline

namespace Libp2p.ShellSockaddr.ARM64
open Arm64
open Libp2p.ShellRoom (InBytes)
open Libp2p.VarintLength.ARM64 (StepsN ambient applyStateWrites)

def Run (layout : Layout) (base : Addr) (s f : State) : Prop :=
  Retires layout (program layout base) (callTrace base s) s f

def OutputRange (s : State) (a : Addr) : Prop :=
  InBytes a (s.readReg64 .x1) 32 ∨ InBytes a (s.readReg64 .x2) 8

def DataRange (s : State) (write : Bool) (a : Addr) : Prop :=
  if write then OutputRange s a else InBytes a (s.readReg64 .x0) 32

def ReferenceClaim (layout : Layout) : Prop := ∀ base s, Entry layout base s →
  ∃ f, Run layout base s f ∧ f.readReg64 .x0 = 0#64 ∧ f.mem = referenceMemory layout s ∧
    f.mem.read64 (s.readReg64 .x2) = resultLength (addressValue s)

def ABIClaim (layout : Layout) : Prop := ∀ base s, Entry layout base s →
  ∃ f, Run layout base s f ∧ f.pc = s.readReg64 .lr ∧ f.sp = s.sp ∧ f.status = s.status ∧
    ∀ i : BitVec 5, i ∉ [0#5, 9#5, 10#5, 11#5, 12#5] → f.readReg64 (.gpr i) = s.readReg64 (.gpr i)

def MemoryClaim (layout : Layout) : Prop := ∀ base s, Entry layout base s →
  ∃ f, Run layout base s f ∧
    (∀ a, ¬ OutputRange s a → f.mem.cells a = s.mem.cells a) ∧
    (∀ a, f.mem.perm a = s.mem.perm a) ∧
    ∀ event ∈ callTrace base s, ∀ e ∈ event.2, ∀ i : Fin e.width,
      DataRange s e.write (e.address + BitVec.ofNat 64 i.val)

def TerminationClaim (layout : Layout) : Prop := ∀ base s, Entry layout base s →
  ∃ f, Run layout base s f ∧ StepsN (program layout base) 16 s f ∧
    f.pc = s.readReg64 .lr ∧ (∀ g, StepsN (program layout base) 16 s g → g = f) ∧
    (∀ event ∈ callTrace base s, event.1 ≠ s.readReg64 .lr)

def ConcurrencyClaim (layout : Layout) : Prop := ∀ base s, Entry layout base s →
  ∀ slots : List (List (Addr × BitVec 8)), slots.length = 17 →
    (∀ w ∈ slots.flatten, s.mem.canWrite w.1 1 = true ∧ ¬ Protected base s w.1) →
    ∃ f, Run layout base s f ∧ f.mem = referenceMemory layout s ∧
      Interleaves layout (program layout base) (callTrace base s) s (applyStateWrites f slots.flatten) ∧
      ∀ a, OutputRange s a →
        (applyStateWrites f slots.flatten).mem.cells a = (referenceMemory layout s).cells a

def PublicTraceClaim (layout : Layout) : Prop := ∀ base s t, Entry layout base s → Entry layout base t →
  s.readReg64 .x0 = t.readReg64 .x0 → s.readReg64 .x1 = t.readReg64 .x1 →
  s.readReg64 .x2 = t.readReg64 .x2 → s.readReg64 .lr = t.readReg64 .lr →
  isIPv6 s = isIPv6 t →
  ∃ f g, Run layout base s f ∧ Run layout base t g ∧ callTrace base s = callTrace base t

def DisclosureClaim (layout : Layout) : Prop := ∀ base s, Entry layout base s →
  ∃ f, Run layout base s f ∧ f.mem = referenceMemory layout s ∧
    f.readReg64 .x0 = 0#64 ∧ ambient f = ambient s

def timingSafe : Instr → Bool
  | .ldr .W64 .X64 false _ (.Offset _ _) | .ldr .W32 .W32 false _ (.Offset _ _)
  | .str _ _ (.Offset _ _) | .ldp .W64 false _ _ (.Offset _ _) | .stp .W64 _ _ (.Offset _ _)
  | .dataProc1 .W32 .REV16 _ _ | .addSubImm .W64 .SUBS _ _ 6 false
  | .bCond .EQ 40 | .moveWide _ .MOVZ _ _ 0 | .ret .lr => true
  | _ => false

def TimingClaim (layout : Layout) : Prop := (instructions layout).all timingSafe = true ∧
  ∀ base s, Entry layout base s →
    ∃ f, Run layout base s f ∧ StepsN (program layout base) 16 s f

def EffectsClaim (layout : Layout) : Prop := ∀ base s, Entry layout base s →
  ∃ f, Run layout base s f ∧ f.trace = s.trace ∧ ambient f = ambient s

def requirements (layout : Layout) : Discv5.Baseline.Requirements where
  image := Discv5.Baseline.arm64Image (words layout)
  reference := ReferenceClaim layout
  abi := ABIClaim layout
  memorySafety := MemoryClaim layout
  termination := TerminationClaim layout
  concurrency := ConcurrencyClaim layout
  publicTrace := PublicTraceClaim layout
  disclosure := DisclosureClaim layout
  timing := TimingClaim layout
  effects := EffectsClaim layout

def Linux.requirements : Discv5.Baseline.Requirements := ARM64.requirements .linux
def MacOS.requirements : Discv5.Baseline.Requirements := ARM64.requirements .macos
def Windows.requirements : Discv5.Baseline.Requirements := ARM64.requirements .windows

end Libp2p.ShellSockaddr.ARM64
