import Models.PartialFlagsARM64Contract
import Proofs.Baseline

namespace Libp2p.PartialFlags.ARM64
open Arm64
open Libp2p.VarintLength.ARM64 (StepsN ambient applyStateWrites)

def result (s : State) : Word := (input s).result

def Run (base : Word) (s final : State)  : Prop :=
  ObservedRun base s (trace base (input s)) final

def ReferenceClaim : Prop := ∀ base s bytes,
  CallBoundary base s bytes →
  ∃ final, Run base s final ∧ final.readReg64 .x0 = 0#64 ∧
    final.mem.read64 (s.readReg64 .x2) = result s

def ABIClaim : Prop := ∀ base s bytes,
  CallBoundary base s bytes →
  ∃ final, Run base s final ∧ final.pc = s.readReg64 .lr ∧
    final.sp = s.sp ∧ final.status = s.status ∧
    ∀ i : BitVec 5, i ∉ [0#5, 3#5, 4#5, 5#5] →
      final.readReg64 (.gpr i) = s.readReg64 (.gpr i)

def MemoryClaim : Prop := ∀ base s bytes,
  CallBoundary base s bytes →
  ∃ final, Run base s final ∧
    (∀ a, ¬Contains (s.readReg64 .x2) 8 a → final.mem.cells a = s.mem.cells a) ∧
    (∀ a, final.mem.perm a = s.mem.perm a) ∧
    (∀ event ∈ trace base (input s), ∀ p n,
      Access.read p n ∈ event.2 → ∀ j : Fin n,
        Contains (s.readReg64 .x0) bytes (p + BitVec.ofNat 64 j.val) ∨
        Contains (s.readReg64 .x1) 16 (p + BitVec.ofNat 64 j.val))

def TerminationClaim : Prop := ∀ base s bytes,
  CallBoundary base s bytes →
  ∃ final, Run base s final ∧
    (trace base (input s)).length ≤ 23 ∧
    StepsN (program base) (trace base (input s)).length s final ∧
    final.pc = s.readReg64 .lr ∧
    (∀ other, StepsN (program base) (trace base (input s)).length s other → other = final) ∧
    (∀ event ∈ trace base (input s), event.1 ≠ s.readReg64 .lr)

def ConcurrencyClaim : Prop := ∀ base s bytes,
  CallBoundary base s bytes →
  ∀ slots : List (List Write), slots.length = (trace base (input s)).length + 1 →
    Disjoint slots.flatten (trace base (input s)) →
    (∀ w ∈ slots.flatten, s.mem.canWrite w.1 1 = true ∧ ¬Contains (s.readReg64 .lr) 4 w.1) →
    ∃ serial, Run base s serial ∧
      Interleaves base s (trace base (input s)) (applyStateWrites serial slots.flatten) ∧
      ∀ j : Fin 8, let a := s.readReg64 .x2 + BitVec.ofNat 64 j.val
        (applyStateWrites serial slots.flatten).mem.cells a = serial.mem.cells a

def PublicTraceClaim : Prop := ∀ base s t bytes,
  CallBoundary base s bytes → CallBoundary base t bytes →
  s.readReg64 .x0 = t.readReg64 .x0 → s.readReg64 .x1 = t.readReg64 .x1 →
  s.readReg64 .x2 = t.readReg64 .x2 →
  (input s).enabled = (input t).enabled →
  negotiated (input s).capability = negotiated (input t).capability →
  (input s).capabilityAddress = (input t).capabilityAddress →
  (input s).subscriptionAddress = (input t).subscriptionAddress →
  ∃ left right, Run base s left ∧ Run base t right ∧
    trace base (input s) = trace base (input t)

def DisclosureClaim : Prop := ∀ base s bytes,
  CallBoundary base s bytes →
  ∃ final, Run base s final ∧ final.readReg64 .x0 = 0#64 ∧
    final.mem = s.mem.write64 (s.readReg64 .x2) (result s) ∧
    ambient final = ambient s

def timingSafe : Instr → Bool
  | .ldr .W64 .X64 false _ (.Offset _ _)
  | .str .X64 _ (.Offset _ _) | .cbz .W64 false _ _ | .bCond .EQ _ | .b _
  | .addSubShift .W64 .ADD _ _ _ .LSL 0 | .dataProc3 .W64 .MADD _ _ _ _
  | .logicalImm .W64 .ANDS .xzr _ _ | .bitfield .W64 .UBFM _ _ 3 4
  | .moveWide .W64 .MOVZ _ _ _ | .ret .lr => true
  | _ => false

def TimingClaim : Prop := instructions.all timingSafe = true ∧
  ∀ base s bytes, CallBoundary base s bytes →
    ∃ final, Run base s final ∧
      StepsN (program base) (trace base (input s)).length s final

def EffectsClaim : Prop := ∀ base s bytes,
  CallBoundary base s bytes →
  ∃ final, Run base s final ∧ final.trace = s.trace ∧ ambient final = ambient s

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

end Libp2p.PartialFlags.ARM64
