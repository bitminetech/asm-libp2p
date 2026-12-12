import Models.SeenDeliveredARM64Contract
import Proofs.Baseline

namespace Libp2p.SeenDelivered.ARM64
open Arm64
open Libp2p.VarintLength.ARM64 (StepsN ambient applyStateWrites)

def result (s : State) (entries : List (BitVec 16)) : Word :=
  membership (s.mem.read64 (s.readReg64 .x0)) entries

def Run (base : Word) (s final : State) (entries : List (BitVec 16)) : Prop :=
  ObservedRun base s (events base s entries) final

def ReferenceClaim : Prop := ∀ base s entries,
  CallBoundary base s entries →
  ∃ final, Run base s final entries ∧ final.readReg64 .x0 = 0#64 ∧
    final.mem.read64 (s.readReg64 .x2) = result s entries

def ABIClaim : Prop := ∀ base s entries,
  CallBoundary base s entries →
  ∃ final, Run base s final entries ∧ final.pc = s.readReg64 .lr ∧
    final.sp = s.sp ∧ final.status = s.status ∧
    ∀ i : BitVec 5, i ∉ [0#5, 1#5, 3#5, 4#5, 5#5] →
      final.readReg64 (.gpr i) = s.readReg64 (.gpr i)

def MemoryClaim : Prop := ∀ base s entries,
  CallBoundary base s entries →
  ∃ final, Run base s final entries ∧
    (∀ a, ¬Contains (s.readReg64 .x2) 8 a → final.mem.cells a = s.mem.cells a) ∧
    (∀ a, final.mem.perm a = s.mem.perm a) ∧
    (∀ event ∈ events base s entries, ∀ p n,
      Access.read p n ∈ event.2 → ∀ j : Fin n,
        Contains (s.readReg64 .x0) 16 (p + BitVec.ofNat 64 j.val) ∨
        Contains (s.readReg64 .x1) (2 * capacity) (p + BitVec.ofNat 64 j.val))

def TerminationClaim : Prop := ∀ base s entries,
  CallBoundary base s entries →
  ∃ final, Run base s final entries ∧
    (events base s entries).length ≤ 6 * entries.length + 11 ∧
    StepsN (program base) (events base s entries).length s final ∧
    final.pc = s.readReg64 .lr ∧
    (∀ other, StepsN (program base) (events base s entries).length s other → other = final) ∧
    (∀ event ∈ events base s entries, event.1 ≠ s.readReg64 .lr)

def ConcurrencyClaim : Prop := ∀ base s entries,
  CallBoundary base s entries →
  ∀ slots : List (List Write), slots.length = (events base s entries).length + 1 →
    Disjoint slots.flatten (events base s entries) →
    (∀ w ∈ slots.flatten, s.mem.canWrite w.1 1 = true ∧ ¬Contains (s.readReg64 .lr) 4 w.1) →
    ∃ serial, Run base s serial entries ∧
      Interleaves base s (events base s entries) (applyStateWrites serial slots.flatten) ∧
      ∀ j : Fin 8, let a := s.readReg64 .x2 + BitVec.ofNat 64 j.val
        (applyStateWrites serial slots.flatten).mem.cells a = serial.mem.cells a

def PublicTraceClaim : Prop := ∀ base s t entries,
  CallBoundary base s entries → CallBoundary base t entries →
  s.readReg64 .x0 = t.readReg64 .x0 → s.readReg64 .x1 = t.readReg64 .x1 →
  s.readReg64 .x2 = t.readReg64 .x2 →
  s.mem.read64 (s.readReg64 .x0) = t.mem.read64 (t.readReg64 .x0) →
  ∃ left right, Run base s left entries ∧ Run base t right entries ∧
    events base s entries = events base t entries

def DisclosureClaim : Prop := ∀ base s entries,
  CallBoundary base s entries →
  ∃ final, Run base s final entries ∧ final.readReg64 .x0 = 0#64 ∧
    final.mem = s.mem.write64 (s.readReg64 .x2) (result s entries) ∧
    ambient final = ambient s

def timingSafe : Instr → Bool
  | .ldr .W64 .X64 false _ (.Offset _ _) | .ldr .W32 .H16 false _ (.PostIndex _ _)
  | .str .X64 _ (.Offset _ _) | .cbz .W64 false _ _ | .bCond .EQ _ | .b _
  | .addSubShift .W64 .SUBS _ _ _ .LSL 0 | .addSubImm .W64 .SUB _ _ _ false
  | .moveWide .W64 .MOVZ _ _ _ | .ret .lr => true
  | _ => false

def TimingClaim : Prop := instructions.all timingSafe = true ∧
  ∀ base s entries, CallBoundary base s entries →
    ∃ final, Run base s final entries ∧
      StepsN (program base) (events base s entries).length s final

def EffectsClaim : Prop := ∀ base s entries,
  CallBoundary base s entries →
  ∃ final, Run base s final entries ∧ final.trace = s.trace ∧ ambient final = ambient s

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

end Libp2p.SeenDelivered.ARM64
