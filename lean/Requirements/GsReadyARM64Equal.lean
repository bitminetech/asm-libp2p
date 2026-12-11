import Requirements.GsReadyARM64
import Proofs.Baseline

namespace Libp2p.GsReady.ARM64
open Arm64
open Libp2p.VarintLength.ARM64 (StepsN ambient applyStateWrites)

def Run (base : BitVec 64) (s final : State) : Prop :=
  Retires (program base) (callTrace base s) s final

def ReferenceClaim : Prop := ∀ base s, Entry base s →
  ∃ final, Run base s final ∧ final.readReg64 .x0 = 0#64 ∧ final.mem = referenceMemory s ∧
    final.mem.read64 (s.readReg64 .x1) = result s ∧
    (result s).toNat ≤ 1

def ABIClaim : Prop := ∀ base s, Entry base s →
  ∃ final, Run base s final ∧ final.pc = s.readReg64 .lr ∧
    final.sp = s.sp ∧ final.status = s.status ∧
    ∀ i : BitVec 5, i ∉ [0#5, 2#5] → final.readReg64 (.gpr i) = s.readReg64 (.gpr i)

def MemoryClaim : Prop := ∀ base s, Entry base s →
  ∃ final, Run base s final ∧
    (∀ a, ¬ InBytes a (s.readReg64 .x1) 8 → final.mem.cells a = s.mem.cells a) ∧
    (∀ a, final.mem.perm a = s.mem.perm a) ∧
    (∀ event ∈ callTrace base s, ∀ p n, event.2 = some (p, n) →
      ∀ i : Fin n, InBytes (p + BitVec.ofNat 64 i.val) (s.readReg64 .x0) 88 ∨
        InBytes (p + BitVec.ofNat 64 i.val) (s.readReg64 .x1) 8)

def TerminationClaim : Prop := ∀ base s, Entry base s →
  ∃ final, Run base s final ∧ StepsN (program base) (path s).length s final ∧
    final.pc = s.readReg64 .lr ∧
    (∀ other, StepsN (program base) (path s).length s other → other = final) ∧
    (∀ event ∈ callTrace base s, event.1 ≠ s.readReg64 .lr)

def ConcurrencyClaim : Prop := ∀ base s, Entry base s →
  ∀ slots : List (List (BitVec 64 × BitVec 8)), slots.length = (callTrace base s).length + 1 →
    (∀ w ∈ slots.flatten, s.mem.canWrite w.1 1 = true ∧ ¬ Protected base s w.1) →
    ∃ serial, Run base s serial ∧ serial.mem = referenceMemory s ∧
      Interleaves (program base) (callTrace base s) s (applyStateWrites serial slots.flatten) ∧
      ∀ i : Fin 8,
        let a := s.readReg64 .x1 + BitVec.ofNat 64 i.val
        (applyStateWrites serial slots.flatten).mem.cells a = (referenceMemory s).cells a

def PublicTraceClaim : Prop := ∀ base s t, Entry base s → Entry base t →
  s.readReg64 .x0 = t.readReg64 .x0 → s.readReg64 .x1 = t.readReg64 .x1 →
  s.readReg64 .lr = t.readReg64 .lr → accessClass s = accessClass t →
  ∃ sf tf, Run base s sf ∧ Run base t tf ∧ callTrace base s = callTrace base t

def DisclosureClaim : Prop := ∀ base s, Entry base s →
  ∃ final, Run base s final ∧ final.mem = referenceMemory s ∧
    final.readReg64 .x0 = 0#64 ∧ ambient final = ambient s

def timingSafe : Instr → Bool
  | .ldr .W64 .X64 false _ (.Offset _ _) | .str .X64 _ (.Offset _ _)
  | .addSubImm .W32 .SUBS .xzr _ 1 false | .addSubImm .W64 .ADDS .xzr _ 1 false
  | .ldr .W32 .W32 false _ (.Offset _ _) | .logicalImm .W64 .ANDS .xzr _ 2
  | .bCond .EQ 20 | .bCond .NE 32 | .b 8
  | .condSelect .W64 .CSINC _ _ _ .EQ
  | .moveWide .W64 .MOVZ _ _ _ | .ret .lr => true
  | _ => false

def TimingClaim : Prop := (instructions).all timingSafe = true ∧
  ∀ base s, Entry base s →
    ∃ final, Run base s final ∧ StepsN (program base) (path s).length s final

def EffectsClaim : Prop := ∀ base s, Entry base s →
  ∃ final, Run base s final ∧ final.trace = s.trace ∧ ambient final = ambient s

def requirements : Discv5.Baseline.Requirements where
  image := Discv5.Baseline.arm64Image (words)
  reference := ReferenceClaim
  abi := ABIClaim
  memorySafety := MemoryClaim
  termination := TerminationClaim
  concurrency := ConcurrencyClaim
  publicTrace := PublicTraceClaim
  disclosure := DisclosureClaim
  timing := TimingClaim
  effects := EffectsClaim

end Libp2p.GsReady.ARM64
