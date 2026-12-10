import Requirements.ShellPollSetARM64
import Proofs.Baseline

namespace Libp2p.ShellPollSet.ARM64

open Arm64
open Libp2p.VarintLength.ARM64 (StepsN ambient applyStateWrites)

def Run (layout : Layout) (base : BitVec 64) (s final : State) : Prop :=
  Retires layout (program layout base) (callTrace layout base s) s final

def ReferenceClaim (layout : Layout) : Prop := ∀ base s, Entry layout base s →
  ∃ final, Run layout base s final ∧ final.readReg64 .x0 = 0#64 ∧
    final.mem = referenceMemory layout s

def ABIClaim (layout : Layout) : Prop := ∀ base s, Entry layout base s →
  ∃ final, Run layout base s final ∧ final.pc = s.readReg64 .lr ∧
    final.sp = s.sp ∧ final.status = s.status ∧
    ∀ i : BitVec 5, i ∉ [0#5, 1#5, 2#5, 3#5, 4#5] → final.readReg64 (.gpr i) = s.readReg64 (.gpr i)

def MemoryClaim (layout : Layout) : Prop := ∀ base s, Entry layout base s →
  ∃ final, Run layout base s final ∧
    (∀ a, ¬ InBytes a (record layout s) layout.stride → final.mem.cells a = s.mem.cells a) ∧
    (∀ a, final.mem.perm a = s.mem.perm a) ∧
    (∀ i : Fin 4, layout = .windows →
      final.mem.cells (record layout s + BitVec.ofNat 64 (12 + i.val)) =
        s.mem.cells (record layout s + BitVec.ofNat 64 (12 + i.val))) ∧
    (∃ count, (indexWord s).toNat < count ∧
      (record layout s).toNat = (s.readReg64 .x3).toNat + (indexWord s).toNat * layout.stride ∧
      (record layout s).toNat + layout.stride ≤ (s.readReg64 .x3).toNat + count * layout.stride ∧
      (s.readReg64 .x3).toNat + count * layout.stride ≤ 2 ^ 64 ∧ (record layout s).toNat % 8 = 0) ∧
    (∀ event ∈ callTrace layout base s, ∀ p n, event.2 = some (p, n) →
      ∀ i : Fin n, Protected layout base s (p + BitVec.ofNat 64 i.val))

def TerminationClaim (layout : Layout) : Prop := ∀ base s, Entry layout base s →
  ∃ final, Run layout base s final ∧ StepsN (program layout base) 9 s final ∧
    final.pc = s.readReg64 .lr ∧
    (∀ other, StepsN (program layout base) 9 s other → other = final) ∧
    (∀ event ∈ callTrace layout base s, event.1 ≠ s.readReg64 .lr)

def ConcurrencyClaim (layout : Layout) : Prop := ∀ base s, Entry layout base s →
  ∀ slots : List (List (BitVec 64 × BitVec 8)), slots.length = 10 →
    (∀ w ∈ slots.flatten, s.mem.canWrite w.1 1 = true ∧ ¬ Protected layout base s w.1) →
    ∃ serial, Run layout base s serial ∧ serial.mem = referenceMemory layout s ∧
      Interleaves layout (program layout base) (callTrace layout base s) s
        (applyStateWrites serial slots.flatten) ∧
      ∀ i : Fin layout.stride,
        let a := record layout s + BitVec.ofNat 64 i.val
        (applyStateWrites serial slots.flatten).mem.cells a = (referenceMemory layout s).cells a

def PublicTraceClaim (layout : Layout) : Prop := ∀ base s t,
  Entry layout base s → Entry layout base t →
  (∀ r ∈ [Reg.x0, Reg.x1, Reg.x2, Reg.x3, Reg.lr], s.readReg64 r = t.readReg64 r) →
  indexWord s = indexWord t →
  ∃ sf tf, Run layout base s sf ∧ Run layout base t tf ∧ callTrace layout base s = callTrace layout base t

def DisclosureClaim (layout : Layout) : Prop := ∀ base s, Entry layout base s →
  ∃ final, Run layout base s final ∧ final.mem = referenceMemory layout s ∧
    final.readReg64 .x0 = 0#64 ∧ ambient final = ambient s

def timingSafe : Instr → Bool
  | .ldr .W64 .X64 false _ (.Offset _ _) | .ldr .W32 .H16 false _ (.Offset _ _)
  | .ldr .W32 .W32 false _ (.Offset _ _) | .str .X64 _ (.Offset _ _)
  | .str .W32 _ (.Offset _ _) | .str .H16 _ (.Offset _ _)
  | .ret _ | .moveWide .W64 .MOVZ _ _ _ | .addSubShift .W64 .ADD _ _ _ .LSL _ => true
  | _ => false

def TimingClaim (layout : Layout) : Prop := (instructions layout).all timingSafe = true ∧
  ∀ base s, Entry layout base s → ∃ final, Run layout base s final ∧ StepsN (program layout base) 9 s final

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

def POSIX.requirements := Libp2p.ShellPollSet.ARM64.requirements .posix
def Windows.requirements := Libp2p.ShellPollSet.ARM64.requirements .windows

end Libp2p.ShellPollSet.ARM64
