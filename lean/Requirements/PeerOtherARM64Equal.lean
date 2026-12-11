import Models.PeerOtherARM64Contract
import Proofs.Baseline

namespace Libp2p.PeerOther.ARM64
open Arm64
open Libp2p.VarintLength.ARM64 (StepsN ambient applyStateWrites)

def result (s : State) (exclude table : Nat) (entries : List Entry) : Word :=
  BitVec.ofNat 64 (reference (s.mem.read64 (s.readReg64 .x1)) exclude table entries)

def events (base : Word) (s : State) (exclude table : Nat) (entries : List Entry) : List Observation :=
  publicObservations base (s.readReg64 .x0) (s.readReg64 .x1) (s.readReg64 .x2)
    (s.mem.read64 (s.readReg64 .x1)) exclude table entries

def Run (base : Word) (s final : State) (exclude table : Nat) (entries : List Entry) : Prop :=
  ObservedRun base s (events base s exclude table entries) final

def ReferenceClaim : Prop := ∀ base s extent table exclude entries,
  CallBoundary base s extent table exclude entries →
  ∃ final, Run base s final exclude table entries ∧ final.readReg64 .x0 = 0#64 ∧
    final.mem.read64 (s.readReg64 .x2) = result s exclude table entries

def ABIClaim : Prop := ∀ base s extent table exclude entries,
  CallBoundary base s extent table exclude entries →
  ∃ final, Run base s final exclude table entries ∧ final.pc = s.readReg64 .lr ∧
    final.sp = s.sp ∧ final.status = s.status ∧
    ∀ i : BitVec 5, i ∉ [0#5, 3#5, 4#5, 5#5, 6#5, 7#5, 8#5] →
      final.readReg64 (.gpr i) = s.readReg64 (.gpr i)

def MemoryClaim : Prop := ∀ base s extent table exclude entries,
  CallBoundary base s extent table exclude entries →
  ∃ final, Run base s final exclude table entries ∧
    (∀ a, ¬Contains (s.readReg64 .x2) 8 a → final.mem.cells a = s.mem.cells a) ∧
    (∀ a, final.mem.perm a = s.mem.perm a) ∧
    (∀ event ∈ events base s exclude table entries, ∀ p n,
      Access.read p n ∈ event.2 → ∀ j : Fin n,
        Contains (s.readReg64 .x0) extent (p + BitVec.ofNat 64 j.val) ∨
        Contains (s.readReg64 .x1) 16 (p + BitVec.ofNat 64 j.val))

def TerminationClaim : Prop := ∀ base s extent table exclude entries,
  CallBoundary base s extent table exclude entries →
  ∃ final, Run base s final exclude table entries ∧
    (events base s exclude table entries).length ≤ 16 * entries.length + 22 ∧
    StepsN (program base) (events base s exclude table entries).length s final ∧
    final.pc = s.readReg64 .lr ∧
    (∀ other, StepsN (program base) (events base s exclude table entries).length s other → other = final) ∧
    (∀ event ∈ events base s exclude table entries, event.1 ≠ s.readReg64 .lr)

def ConcurrencyClaim : Prop := ∀ base s extent table exclude entries,
  CallBoundary base s extent table exclude entries →
  ∀ slots : List (List Write), slots.length = (events base s exclude table entries).length + 1 →
    Disjoint slots.flatten (events base s exclude table entries) →
    (∀ w ∈ slots.flatten, s.mem.canWrite w.1 1 = true ∧ ¬Contains (s.readReg64 .lr) 4 w.1) →
    ∃ serial, Run base s serial exclude table entries ∧
      Interleaves base s (events base s exclude table entries) (applyStateWrites serial slots.flatten) ∧
      ∀ j : Fin 8, let a := s.readReg64 .x2 + BitVec.ofNat 64 j.val
        (applyStateWrites serial slots.flatten).mem.cells a = serial.mem.cells a

def PublicTraceClaim : Prop := ∀ base s t extent table exclude entries,
  CallBoundary base s extent table exclude entries → CallBoundary base t extent table exclude entries →
  s.readReg64 .x0 = t.readReg64 .x0 → s.readReg64 .x1 = t.readReg64 .x1 →
  s.readReg64 .x2 = t.readReg64 .x2 →
  s.mem.read64 (s.readReg64 .x1) = t.mem.read64 (t.readReg64 .x1) →
  ∃ left right, Run base s left exclude table entries ∧ Run base t right exclude table entries ∧
    events base s exclude table entries = events base t exclude table entries

def DisclosureClaim : Prop := ∀ base s extent table exclude entries,
  CallBoundary base s extent table exclude entries →
  ∃ final, Run base s final exclude table entries ∧ final.readReg64 .x0 = 0#64 ∧
    final.mem = s.mem.write64 (s.readReg64 .x2) (result s exclude table entries) ∧
    ambient final = ambient s

def timingSafe : Instr → Bool
  | .ldr .W64 .X64 false _ (.Offset _ _) | .ldr .W32 .W32 false _ (.Offset _ _)
  | .ldp .W64 false _ _ (.Offset _ _) | .str .X64 _ (.Offset _ _)
  | .cbz .W64 false _ _ | .bCond .EQ _ | .bCond .NE _ | .b _
  | .addSubShift .W64 .ADD _ _ _ .LSL 0 | .addSubShift .W64 .SUBS _ _ _ .LSL 0
  | .addSubImm .W32 .SUBS _ _ _ false | .addSubImm .W64 .ADD _ _ _ false
  | .addSubImm .W64 .SUB _ _ _ false | .moveWide .W64 .MOVZ _ _ _ | .ret .lr => true
  | _ => false

def TimingClaim : Prop := instructions.all timingSafe = true ∧
  ∀ base s extent table exclude entries, CallBoundary base s extent table exclude entries →
    ∃ final, Run base s final exclude table entries ∧
      StepsN (program base) (events base s exclude table entries).length s final

def EffectsClaim : Prop := ∀ base s extent table exclude entries,
  CallBoundary base s extent table exclude entries →
  ∃ final, Run base s final exclude table entries ∧ final.trace = s.trace ∧ ambient final = ambient s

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

end Libp2p.PeerOther.ARM64
