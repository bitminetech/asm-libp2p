import Models.McSentARM64Contract
import Proofs.Baseline

namespace Libp2p.McSent.ARM64
open Arm64
open Libp2p.VarintLength.ARM64 (StepsN ambient applyStateWrites)

def Run (base : Word) (s final : State) : Prop :=
  ObservedRun base s (trace base (input s)) final

def ReferenceClaim : Prop := ∀ base s bytes peers,
  CallBoundary base s bytes peers →
  ∃ final, Run base s final ∧ final.readReg64 .x0 = 0#64 ∧
    final.mem.read64 (input s).out = (input s).result

def ABIClaim : Prop := ∀ base s bytes peers,
  CallBoundary base s bytes peers →
  ∃ final, Run base s final ∧ final.pc = s.readReg64 .lr ∧
    final.sp = s.sp ∧ final.status = s.status ∧
    ∀ reg : BitVec 5, reg ∉ [0#5, 1#5, 2#5, 3#5, 4#5, 5#5, 6#5, 7#5, 8#5, 9#5] →
      final.readReg64 (.gpr reg) = s.readReg64 (.gpr reg)

def MemoryClaim : Prop := ∀ base s bytes peers,
  CallBoundary base s bytes peers →
  ∃ final, Run base s final ∧
    (∀ a, (¬(input s).sends ∨ ¬Contains (input s).slot 8 a) →
      ¬Contains (input s).out 8 a → final.mem.cells a = s.mem.cells a) ∧
    (∀ a, final.mem.perm a = s.mem.perm a) ∧
    (∀ event ∈ trace base (input s), ∀ p n,
      Access.read p n ∈ event.2 → ∀ j : Fin n,
        Contains (input s).query 16 (p + BitVec.ofNat 64 j.val) ∨
        Contains (input s).entry bytes (p + BitVec.ofNat 64 j.val))

def TerminationClaim : Prop := ∀ base s bytes peers,
  CallBoundary base s bytes peers →
  ∃ final, Run base s final ∧
    (trace base (input s)).length = (if (input s).sends then 23 else 18) ∧
    StepsN (program base) (trace base (input s)).length s final ∧
    final.pc = s.readReg64 .lr ∧
    (∀ other, StepsN (program base) (trace base (input s)).length s other → other = final) ∧
    (∀ event ∈ trace base (input s), event.1 ≠ s.readReg64 .lr)

def ConcurrencyClaim : Prop := ∀ base s bytes peers,
  CallBoundary base s bytes peers →
  ∀ slots : List (List Write), slots.length = (trace base (input s)).length + 1 →
    Disjoint slots.flatten (trace base (input s)) →
    (∀ w ∈ slots.flatten, s.mem.canWrite w.1 1 = true ∧
      ¬Contains (input s).entry bytes w.1 ∧ ¬Contains (input s).out 8 w.1 ∧
      ¬Contains (s.readReg64 .lr) 4 w.1) →
    ∃ serial, Run base s serial ∧
      Interleaves base s (trace base (input s)) (applyStateWrites serial slots.flatten) ∧
      ∀ a, Contains (input s).entry bytes a ∨ Contains (input s).out 8 a →
        (applyStateWrites serial slots.flatten).mem.cells a = serial.mem.cells a

def PublicTraceClaim : Prop := ∀ base s t bytes peers,
  CallBoundary base s bytes peers → CallBoundary base t bytes peers →
  (input s).entry = (input t).entry → (input s).query = (input t).query →
  (input s).out = (input t).out → (input s).peer = (input t).peer →
  ((input s).sends ↔ (input t).sends) →
  ∃ left right, Run base s left ∧ Run base t right ∧ trace base (input s) = trace base (input t)

def DisclosureClaim : Prop := ∀ base s bytes peers,
  CallBoundary base s bytes peers →
  ∃ final, Run base s final ∧ final.readReg64 .x0 = 0#64 ∧
    final.mem = (input s).finalMemory ∧ ambient final = ambient s

def timingSafe : Instr → Bool
  | .logicalShift .W64 .ORR _ _ _ .LSL 0 | .ldp .W64 false _ _ (.Offset _ _)
  | .bitfield .W64 .UBFM _ _ _ _ | .logicalImm .W64 .AND _ _ _
  | .addSubImm .W64 .ADD _ _ _ false | .addSubImm .W64 .SUBS _ _ _ false
  | .ldr .W64 .X64 false _ (.RegOffset _ _ .UXTX 3)
  | .dataProc2 .W64 .LSRV _ _ _ | .dataProc2 .W64 .LSLV _ _ _
  | .moveWide .W64 .MOVZ _ _ 0 | .condSelect .W64 .CSEL _ _ _ .CC
  | .addSubShift .W64 .SUBS _ _ _ .LSL 0 | .addSubShift .W64 .ADD _ _ _ .LSL 0
  | .bCond .CS _ | .str .X64 _ (.RegOffset _ _ .UXTX 3) | .str .X64 _ (.Offset _ 0)
  | .ret .lr => true
  | _ => false

def TimingClaim : Prop := instructions.all timingSafe = true ∧
  ∀ base s bytes peers, CallBoundary base s bytes peers →
    ∃ final, Run base s final ∧ StepsN (program base) (trace base (input s)).length s final

def EffectsClaim : Prop := ∀ base s bytes peers,
  CallBoundary base s bytes peers →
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

end Libp2p.McSent.ARM64
