import Models.DontwantARM64Contract
import Proofs.Baseline

namespace Libp2p.Dontwant.ARM64
open Arm64
open Libp2p.VarintLength.ARM64 (StepsN ambient applyStateWrites)

def expected (s : State) (q : Request) : Memory :=
  s.mem.write64 (s.readReg64 .x2) (reference q)

def Run (base : Word) (s final : State) (q : Request) : Prop :=
  ObservedRun base s (events base s q) final

def ReferenceClaim : Prop := ∀ base s q,
  CallBoundary base s q →
  ∃ final, Run base s final q ∧ final.readReg64 .x0 = 0#64 ∧
    final.mem = expected s q ∧
    Outcome q

def ABIClaim : Prop := ∀ base s q,
  CallBoundary base s q →
  ∃ final, Run base s final q ∧ final.pc = s.readReg64 .lr ∧
    final.sp = s.sp ∧ final.status = s.status ∧
    ∀ i : BitVec 5, i ∉ [0#5, 1#5, 2#5, 3#5, 4#5, 5#5, 6#5, 7#5, 8#5, 9#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5] →
      final.readReg64 (.gpr i) = s.readReg64 (.gpr i)

def MemoryClaim : Prop := ∀ base s q,
  CallBoundary base s q →
  ∃ final, Run base s final q ∧
    (∀ a, ¬Contains (s.readReg64 .x2) 8 a → final.mem.cells a = s.mem.cells a) ∧
    (∀ a, final.mem.perm a = s.mem.perm a) ∧
    (∀ event ∈ events base s q, ∀ p n,
      Access.read p n ∈ event.2 → ∀ j : Fin n,
        Contains (s.readReg64 .x0) q.extent (p + BitVec.ofNat 64 j.val) ∨
        Contains (s.readReg64 .x1) 32 (p + BitVec.ofNat 64 j.val) ∨
        Contains (s.readReg64 .x2) 16 (p + BitVec.ofNat 64 j.val))

def TerminationClaim : Prop := ∀ base s q,
  CallBoundary base s q →
  ∃ final, Run base s final q ∧
    (events base s q).length ≤ (10 * q.count + 22) * q.entries.length + 20 ∧
    StepsN (program base) (events base s q).length s final ∧
    final.pc = s.readReg64 .lr ∧
    (∀ other, StepsN (program base) (events base s q).length s other → other = final) ∧
    (∀ event ∈ events base s q, event.1 ≠ s.readReg64 .lr)

def ConcurrencyClaim : Prop := ∀ base s q,
  CallBoundary base s q →
  ∀ slots : List (List Write), slots.length = (events base s q).length + 1 →
    Disjoint slots.flatten (events base s q) →
    (∀ w ∈ slots.flatten, s.mem.canWrite w.1 1 = true ∧ ¬Contains (s.readReg64 .lr) 4 w.1 ∧
      ¬Contains (s.readReg64 .x2) 8 w.1) →
    ∃ serial, Run base s serial q ∧
      Interleaves base s (events base s q) (applyStateWrites serial slots.flatten) ∧
      ∀ a, Contains (s.readReg64 .x2) 8 a →
        (applyStateWrites serial slots.flatten).mem.cells a = serial.mem.cells a

def PublicTraceClaim : Prop := ∀ base s t q r,
  CallBoundary base s q → CallBoundary base t r → SameLayout q r →
  s.readReg64 .x0 = t.readReg64 .x0 → s.readReg64 .x1 = t.readReg64 .x1 →
  s.readReg64 .x2 = t.readReg64 .x2 →
  ∃ left right, Run base s left q ∧ Run base t right r ∧ events base s q = events base t r

def DisclosureClaim : Prop := ∀ base s q,
  CallBoundary base s q →
  ∃ final, Run base s final q ∧ final.readReg64 .x0 = 0#64 ∧
    final.mem = expected s q ∧
    ambient final = ambient s

def timingSafe : Instr → Bool
  | .ldr .W64 .X64 false _ (.Offset _ _) | .str .X64 _ (.Offset _ _)
  | .condSelect .W64 .CSEL _ _ _ .EQ | .addSubShift .W64 .ADD _ _ _ .LSL 2
  | .cbz .W64 false _ _ | .ldr .W32 .W32 false _ (.Offset _ _)
  | .bCond .CS _ | .logicalShift .W64 .ORR _ _ _ .LSL 0
  | .bCond .NE _ | .bCond .EQ _ | .b _
  | .addSubShift .W64 .ADD _ _ _ .LSL 0 | .addSubShift .W64 .SUBS .xzr _ _ .LSL 0
  | .ldr .W32 .B8 false _ (.Offset _ _) | .addSubShift .W64 .SUB _ _ _ .LSL 0
  | .addSubImm .W64 .ADD _ _ _ false | .addSubImm .W64 .SUB _ _ _ false
  | .dataProc3 .W64 .MADD _ _ _ _ | .moveWide .W64 .MOVZ _ _ _ | .moveWide .W64 .MOVN _ _ _ | .ret .lr => true
  | _ => false

def TimingClaim : Prop := instructions.all timingSafe = true ∧
  ∀ base s q, CallBoundary base s q →
    ∃ final, Run base s final q ∧
      StepsN (program base) (events base s q).length s final

def EffectsClaim : Prop := ∀ base s q,
  CallBoundary base s q →
  ∃ final, Run base s final q ∧ final.trace = s.trace ∧ ambient final = ambient s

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

end Libp2p.Dontwant.ARM64
