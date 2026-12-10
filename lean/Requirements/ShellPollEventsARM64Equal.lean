import Requirements.ShellPollEventsARM64
import Proofs.Baseline

namespace Libp2p.ShellPollEvents.ARM64
open Arm64
open Libp2p.VarintLength.ARM64 (StepsN ambient)

def Run (layout : Layout) (base : BitVec 64) (s final : State) : Prop :=
  Retires layout (program layout base) (callTrace layout base s) s final

def ReferenceClaim (layout : Layout) : Prop := ∀ base s, Entry layout base s →
  ∃ final, Run layout base s final ∧ final.readReg64 .x0 = 0#64 ∧
    final.mem = referenceMemory layout s ∧
    final.mem.read64 (s.readReg64 .x2) = referenceOutput layout s ∧
    (referenceOutput layout s).toNat < 2 ^ 16

def ABIClaim (layout : Layout) : Prop := ∀ base s, Entry layout base s →
  ∃ final, Run layout base s final ∧ final.pc = s.readReg64 .lr ∧
    final.sp = s.sp ∧ final.status = s.status ∧
    ∀ i : BitVec 5, i ∉ [0#5, 1#5] → final.readReg64 (.gpr i) = s.readReg64 (.gpr i)

def MemoryClaim (layout : Layout) : Prop := ∀ base s, Entry layout base s →
  ∃ final, Run layout base s final ∧
    (∀ a, (∀ i : Fin 8, a ≠ s.readReg64 .x2 + BitVec.ofNat 64 i.val) → final.mem.cells a = s.mem.cells a) ∧
    (∀ a, final.mem.perm a = s.mem.perm a) ∧
    (readAddress layout s).toNat = (s.readReg64 .x1).toNat + offset layout (indexWord s).toNat ∧
    (readAddress layout s).toNat % 2 = 0 ∧
    (∀ event ∈ callTrace layout base s, ∀ p width, event.2 = some (p, width) →
      (p, width) ∈ [(s.readReg64 .x0, 8), (readAddress layout s, 2), (s.readReg64 .x2, 8)])

def TerminationClaim (layout : Layout) : Prop := ∀ base s, Entry layout base s →
  ∃ final, Run layout base s final ∧ StepsN (program layout base) 6 s final ∧
    final.pc = s.readReg64 .lr ∧
    (∀ other, StepsN (program layout base) 6 s other → other = final) ∧
    (∀ event ∈ callTrace layout base s, event.1 ≠ s.readReg64 .lr)

def ConcurrencyClaim (layout : Layout) : Prop := ∀ base s, Entry layout base s →
  ∀ (slots : List (List (BitVec 64 × BitVec 8))), slots.length = 7 →
    (∀ w ∈ slots.flatten, s.mem.canWrite w.1 1 = true) →
    (∀ w ∈ slots.flatten, ∀ j : Fin 24, base + BitVec.ofNat 64 j.val ≠ w.1) →
    (∀ w ∈ slots.flatten, ∀ j : Fin 8, s.readReg64 .x0 + BitVec.ofNat 64 j.val ≠ w.1) →
    (∀ w ∈ slots.flatten, ∀ j : Fin 2, readAddress layout s + BitVec.ofNat 64 j.val ≠ w.1) →
    (∀ w ∈ slots.flatten, ∀ j : Fin 8, s.readReg64 .x2 + BitVec.ofNat 64 j.val ≠ w.1) →
    ∃ final, Interleaves layout (program layout base) (callTrace layout base s) s final ∧
      final.readReg64 .x0 = 0#64 ∧ final.pc = s.readReg64 .lr ∧
      final.sp = s.sp ∧ final.status = s.status ∧
      ∀ j : Fin 8, final.mem.cells (s.readReg64 .x2 + BitVec.ofNat 64 j.val) =
        (referenceMemory layout s).cells (s.readReg64 .x2 + BitVec.ofNat 64 j.val)

def PublicTraceClaim (layout : Layout) : Prop := ∀ base s t,
  Entry layout base s → Entry layout base t →
  s.readReg64 .x0 = t.readReg64 .x0 → s.readReg64 .x1 = t.readReg64 .x1 →
  s.readReg64 .x2 = t.readReg64 .x2 → s.readReg64 .lr = t.readReg64 .lr →
  indexWord s = indexWord t →
  ∃ sf tf, Run layout base s sf ∧ Run layout base t tf ∧ callTrace layout base s = callTrace layout base t

def DisclosureClaim (layout : Layout) : Prop := ∀ base s, Entry layout base s →
  ∃ final, Run layout base s final ∧ final.mem = referenceMemory layout s ∧
    final.readReg64 .x0 = 0#64 ∧ ambient final = ambient s

def timingSafe : Instr → Bool
  | .ldr .W64 .X64 false _ (.Offset _ _) | .ldr .W32 .H16 false _ (.Offset _ _)
  | .str .X64 _ (.Offset _ _) | .ret _ | .moveWide .W64 .MOVZ _ _ _
  | .addSubShift .W64 .ADD _ _ _ .LSL _ => true
  | _ => false

def TimingClaim (layout : Layout) : Prop := (instructions layout).all timingSafe = true ∧
  ∀ base s, Entry layout base s →
    ∃ final, Run layout base s final ∧ StepsN (program layout base) 6 s final

def EffectsClaim (layout : Layout) : Prop := ∀ base s, Entry layout base s →
  ∃ final, Run layout base s final ∧ final.trace = s.trace ∧ ambient final = ambient s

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

def POSIX.requirements := Libp2p.ShellPollEvents.ARM64.requirements .posix
def Windows.requirements := Libp2p.ShellPollEvents.ARM64.requirements .windows

end Libp2p.ShellPollEvents.ARM64
