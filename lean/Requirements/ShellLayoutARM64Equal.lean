import Requirements.ShellLayoutARM64
import Proofs.Baseline

namespace Libp2p.ShellLayout.ARM64
open Arm64
open Libp2p.VarintLength.ARM64 (StepsN ambient applyStateWrites)

def Run (base : BitVec 64) (s final : State) : Prop :=
  Retires (program base) (callTrace base s) s final

def ReferenceClaim : Prop := ∀ base s, Entry base s → ∃ final, Run base s final ∧
  final.readReg64 .x0 = (reference (params s)).status ∧ final.mem = referenceMemory s ∧
    match reference (params s) with
    | .invalidConfig => final.mem = s.mem
    | .ok n => n < 2 ^ 64 ∧ n % 8 = 0 ∧ final.mem.read64 (s.readReg64 .x1) = BitVec.ofNat 64 n

def ABIClaim : Prop := ∀ base s, Entry base s → ∃ final, Run base s final ∧
  final.pc = s.readReg64 .lr ∧ final.sp = s.sp ∧ final.status = s.status ∧
  ∀ i : BitVec 5, i ∉ [0#5, 2#5, 3#5, 4#5, 5#5, 6#5, 7#5, 9#5] →
    final.readReg64 (.gpr i) = s.readReg64 (.gpr i)

def MemoryClaim : Prop := ∀ base s, Entry base s → ∃ final, Run base s final ∧
  (∀ a, (∀ i : Fin 48, a ≠ s.readReg64 .x1 + BitVec.ofNat 64 i.val) →
    final.mem.cells a = s.mem.cells a) ∧
  (∀ a, final.mem.perm a = s.mem.perm a) ∧
  ∀ event ∈ callTrace base s, ∀ p, event.2 = some p →
    p = s.readReg64 .x0 ∨ p = s.readReg64 .x0 + 8 ∨ Field (s.readReg64 .x1) p

def TerminationClaim : Prop := ∀ base s, Entry base s → ∃ final, Run base s final ∧
  StepsN (program base) (callTrace base s).length s final ∧
  (callTrace base s).length ≤ 28 ∧ final.pc = s.readReg64 .lr ∧
  (∀ other, StepsN (program base) (callTrace base s).length s other → other = final) ∧
  (∀ event ∈ callTrace base s, event.1 ≠ s.readReg64 .lr)

/-- Peers may write their own authorized bytes between any two architectural
steps. They have no outstanding operations against this call's borrowed bytes. -/
def ConcurrencyClaim : Prop := ∀ base s, Entry base s →
  ∀ (slots : List (List (BitVec 64 × BitVec 8))), slots.length = (callTrace base s).length + 1 →
    (∀ w ∈ slots.flatten, s.mem.canWrite w.1 1 = true) →
    (∀ w ∈ slots.flatten, ∀ j : Fin 120, base + BitVec.ofNat 64 j.val ≠ w.1) →
    (∀ w ∈ slots.flatten, ∀ j : Fin 16, s.readReg64 .x0 + BitVec.ofNat 64 j.val ≠ w.1) →
    (∀ w ∈ slots.flatten, ∀ j : Fin 48, s.readReg64 .x1 + BitVec.ofNat 64 j.val ≠ w.1) →
    ∃ final, Interleaves (program base) (callTrace base s) s final ∧
      final.readReg64 .x0 = (reference (params s)).status ∧ final.pc = s.readReg64 .lr ∧
      final.sp = s.sp ∧ final.status = s.status ∧
      ∀ j : Fin 48, final.mem.cells (s.readReg64 .x1 + BitVec.ofNat 64 j.val) =
        (referenceMemory s).cells (s.readReg64 .x1 + BitVec.ofNat 64 j.val)

def PublicTraceClaim : Prop := ∀ base s t, Entry base s → Entry base t →
  s.readReg64 .x0 = t.readReg64 .x0 → s.readReg64 .x1 = t.readReg64 .x1 →
  s.readReg64 .lr = t.readReg64 .lr → params s = params t →
  ∃ sf tf, Run base s sf ∧ Run base t tf ∧ callTrace base s = callTrace base t

def DisclosureClaim : Prop := ∀ base s, Entry base s → ∃ final, Run base s final ∧
  final.mem = referenceMemory s ∧ final.readReg64 .x0 = (reference (params s)).status ∧
  ambient final = ambient s

/-- Scalar A64 profile with data-independent ALU latency, including MADD. The
model records the publicly selected instruction path and memory addresses. -/
def timingSafe : Instr → Bool
  | .ldr .W64 .X64 false _ (.Offset _ _) | .str .X64 _ (.Offset _ _) | .ret _ => true
  | .cbz .W64 false _ _ | .bCond .HI _ | .bCond .CC _ => true
  | .moveWide .W64 .MOVZ _ _ _ | .addSubShift .W64 .SUBS _ _ _ .LSL 0 => true
  | .addSubImm .W64 .ADD _ _ _ false | .logicalImm .W64 .AND _ _ _ => true
  | .dataProc3 .W64 .MADD _ _ _ _ => true
  | _ => false

def TimingClaim : Prop := instructions.all timingSafe = true ∧
  ∀ base s, Entry base s → ∃ final, Run base s final ∧
    StepsN (program base) (callTrace base s).length s final ∧ (callTrace base s).length ≤ 28

def EffectsClaim : Prop := ∀ base s, Entry base s → ∃ final, Run base s final ∧
  final.trace = s.trace ∧ ambient final = ambient s

def requirements : Discv5.Baseline.Requirements where
  image := Discv5.Baseline.arm64Image words
  reference := ReferenceClaim
  abi := ABIClaim
  memorySafety := MemoryClaim
  termination := TerminationClaim
  concurrency := ConcurrencyClaim
  publicTrace := PublicTraceClaim
  disclosure := DisclosureClaim
  timing := TimingClaim
  effects := EffectsClaim

end Libp2p.ShellLayout.ARM64
