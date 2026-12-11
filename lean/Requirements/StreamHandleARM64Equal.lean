import Requirements.StreamHandleARM64
import Proofs.Baseline

namespace Libp2p.StreamHandle.ARM64

open Arm64
open MplexHeader (Span)
open VarintLength.ARM64 (ambient applyStateWrites)

variable [placement : Placement]

def Run (base : Val) (s : State) (pick : Selection extent) (final : State) : Prop :=
  Retires base (fullTrace base s pick) s final

def ReferenceClaim : Prop := ∀ base s extent pick, Entry base s extent pick →
  ∃ final, Run base s pick final ∧ final.readReg64 .x0 = 0 ∧
    final.mem = finalMemory s pick ∧ final.mem.read64 (output s) = result s pick

def ABIClaim : Prop := ∀ base s extent pick, Entry base s extent pick →
  ∃ final, Run base s pick final ∧ final.pc = s.readReg64 .lr ∧ final.sp = s.sp ∧
    final.status = s.status ∧ (∀ i : BitVec 5, 5 ≤ i.toNat → final.readReg64 (.gpr i) = s.readReg64 (.gpr i))

def MemoryClaim : Prop := ∀ base s extent pick, Entry base s extent pick →
  ∃ final, Run base s pick final ∧
    (∀ a, ¬ Span (frame s) 48 a → ¬ Span (output s) 8 a → final.mem.cells a = s.mem.cells a) ∧
    (∀ a, final.mem.perm a = s.mem.perm a) ∧
    (∀ e ∈ fullTrace base s pick, ∀ p n w, (p,n,w) ∈ e.2 → AuthorizedAccess s extent p n w)

def TerminationClaim : Prop := ∀ base s extent pick, Entry base s extent pick →
  ∃ final, Run base s pick final ∧ final.pc = s.readReg64 .lr ∧
    (∀ e ∈ fullTrace base s pick, e.1 ≠ s.readReg64 .lr) ∧
    ∀ other, Run base s pick other → other = final

def ConcurrencyClaim : Prop := ∀ base s extent pick, Entry base s extent pick →
  ∀ slots : List (List PeerWrite),
    slots.length = (fullTrace base s pick).length + 1 →
    (∀ w ∈ slots.flatten, s.mem.canWrite w.1 1 = true) →
    (∀ w ∈ slots.flatten, ∀ event ∈ fullTrace base s pick, PeerSafe event w.1) →
    ∃ final, Run base s pick final ∧ final.mem = finalMemory s pick ∧
      Interleaves base s (fullTrace base s pick) slots (applyStateWrites final slots.flatten)

def PublicTraceClaim : Prop := ∀ base s t extent pick,
  Entry base s extent pick → Entry base t extent pick →
  node s = node t → input s = input t → output s = output t → s.sp = t.sp →
  ∃ sf tf, Run base s pick sf ∧ Run base t pick tf ∧ fullTrace base s pick = fullTrace base t pick

def DisclosureClaim : Prop := ∀ base s extent pick, Entry base s extent pick →
  ∃ final, Run base s pick final ∧ final.readReg64 .x0 = 0 ∧
    final.mem = finalMemory s pick ∧ ambient final = ambient s

def timingSafe : Instr → Bool
  | .stp .W64 _ _ _ | .ldp .W64 _ _ _ _ | .ldr _ _ _ _ _ | .str _ _ _
  | .addSubImm .W64 .ADD _ _ _ false | .moveWide _ _ _ _ _ | .bl _ | .ret .lr => true
  | _ => false

def TimingClaim : Prop := instructions.all timingSafe = true ∧
  Handle.ARM64.instructions.all Handle.ARM64.timingSafe = true ∧
  ∀ base s extent pick, Entry base s extent pick →
  ∃ final, Run base s pick final ∧ (fullTrace base s pick).length = 25

def EffectsClaim : Prop := ∀ base s extent pick, Entry base s extent pick →
  ∃ final, Run base s pick final ∧ final.trace = s.trace ∧ ambient final = ambient s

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

def PlacementClaim : Prop := ∀ p : Placement, Discv5.Baseline.Equal (@requirements p)

end Libp2p.StreamHandle.ARM64
