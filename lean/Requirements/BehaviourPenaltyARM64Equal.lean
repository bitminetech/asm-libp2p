import Requirements.BehaviourPenaltyARM64
import Proofs.Baseline

namespace Libp2p.BehaviourPenalty.ARM64
open Arm64
open Libp2p.VarintLength.ARM64 (StepsN applyStateWrites)

def stickyBits (flags : Exceptions) : BitVec 32 :=
  (if flags.invalid then fpsrIOC else 0#32) |||
    (if flags.overflow then fpsrOFC else 0#32) |||
    (if flags.inexact then fpsrIXC else 0#32)

def retained (s : State) : State :=
  { s with regs := RegFile.empty, vregs := VRegFile.empty, pc := 0, mem := Memory.empty, fpsr := 0 }

def Run (base : BitVec 64) (s final : State) : Prop :=
  Retires (program base) (callTrace base s) s final

def ReferenceClaim : Prop := ∀ base s, Entry base s →
  ∃ final, Run base s final ∧ final.readReg64 .x0 = 0#64 ∧ final.mem = referenceMemory s ∧
    final.mem.read64 (s.readReg64 .x0) = (result s).1 ∧
    final.fpsr = (s.fpsr ||| stickyBits (result s).2)

def ABIClaim : Prop := ∀ base s, Entry base s →
  ∃ final, Run base s final ∧ final.pc = s.readReg64 .lr ∧
    final.sp = s.sp ∧ final.status = s.status ∧
    (∀ i : BitVec 5, i ≠ 0 → i ≠ 1 → final.readReg64 (.gpr i) = s.readReg64 (.gpr i)) ∧
    (∀ i : BitVec 5, i ≠ 0 → i ≠ 1 → final.readVReg128 i = s.readVReg128 i)

def MemoryClaim : Prop := ∀ base s, Entry base s →
  ∃ final, Run base s final ∧
    (∀ a, ¬ InBytes a (s.readReg64 .x0) 8 → final.mem.cells a = s.mem.cells a) ∧
    (∀ a, final.mem.perm a = s.mem.perm a) ∧
    (∀ event ∈ callTrace base s, ∀ p n, event.2 = some (p, n) →
      ∀ i : Fin n, InBytes (p + BitVec.ofNat 64 i.val) (s.readReg64 x1) 8 ∨
        InBytes (p + BitVec.ofNat 64 i.val) (s.readReg64 .x0) 8)

def TerminationClaim : Prop := ∀ base s, Entry base s →
  ∃ final, Run base s final ∧ StepsN (program base) 7 s final ∧
    final.pc = s.readReg64 .lr ∧
    (∀ other, StepsN (program base) 7 s other → other = final) ∧
    (∀ event ∈ callTrace base s, event.1 ≠ s.readReg64 .lr)

def ConcurrencyClaim : Prop := ∀ base s, Entry base s →
  ∀ slots : List (List (BitVec 64 × BitVec 8)), slots.length = (callTrace base s).length + 1 →
    (∀ w ∈ slots.flatten, s.mem.canWrite w.1 1 = true ∧ ¬ Protected base s w.1) →
    ∃ serial, Run base s serial ∧ serial.mem = referenceMemory s ∧
      Interleaves (program base) (callTrace base s) s (applyStateWrites serial slots.flatten) ∧
      ∀ i : Fin 8,
        let a := s.readReg64 .x0 + BitVec.ofNat 64 i.val
        (applyStateWrites serial slots.flatten).mem.cells a = (referenceMemory s).cells a

def PublicTraceClaim : Prop := ∀ base s t, Entry base s → Entry base t →
  s.readReg64 x1 = t.readReg64 x1 → s.readReg64 .x0 = t.readReg64 .x0 →
  s.readReg64 .lr = t.readReg64 .lr →
  ∃ sf tf, Run base s sf ∧ Run base t tf ∧ callTrace base s = callTrace base t

def DisclosureClaim : Prop := ∀ base s, Entry base s →
  ∃ final, Run base s final ∧ final.mem = referenceMemory s ∧
    final.readReg64 .x0 = 0#64 ∧ retained final = retained s

def timingSafe : Instr → Bool
  | .ldr .W64 .X64 false _ (.Offset _ _)
  | .ldrSimd .D64 _ (.Offset _ _) | .strSimd .D64 _ (.Offset _ _)
  | .fmovGprVec true 1 0 3 _ _ | .fpDataProc2 1 1 2 _ _
  | .moveWide .W64 .MOVZ _ _ _ | .ret .lr => true
  | _ => false

def TimingClaim : Prop := (instructions).all timingSafe = true ∧
  ∀ base s, Entry base s →
    ∃ final, Run base s final ∧ StepsN (program base) 7 s final

def EffectsClaim : Prop := ∀ base s, Entry base s →
  ∃ final, Run base s final ∧ final.trace = s.trace ∧ retained final = retained s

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

end Libp2p.BehaviourPenalty.ARM64
