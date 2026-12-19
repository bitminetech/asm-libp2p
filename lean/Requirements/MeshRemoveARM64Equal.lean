import Requirements.BehaviourPenaltyARM64Equal
import Requirements.HeapFreeARM64Equal
import Models.MeshRemoveARM64Contract

namespace Libp2p.MeshRemove.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open VarintLength.ARM64 (ambient)

def timingSafe : Instr → Bool
  | .stp .W64 _ _ _ | .ldp .W64 false _ _ _ | .ldr .W64 .X64 false _ _
  | .str .W64 _ _ | .addSubImm .W64 .ADD _ _ _ false
  | .addSubImm .W64 .SUB _ _ _ false | .logicalImm .W64 .AND _ _ _
  | .bl _ | .ret .lr => true
  | _ => false

def Execution (b : Word) (s u : State) (q : Request) :=
  ∃ t v, Segment b s (before b s) t ∧
    ScoreMeshLeave.ARM64.Segment (b+12080) t (inner b s q) v ∧
    Segment b v (after b s) u

def FlagsResult (s t : State) (q : Request) :=
  t.fpsr = ScoreMeshLeave.ARM64.finalFlags s.fpsr q.departure

def PublicTraceClaim : Prop := ∀ b s t q,
  CallBoundary b s q → CallBoundary b t q →
  s.sp = t.sp → (s.readReg64 .x0) = (t.readReg64 .x0) → (s.readReg64 .x1) = (t.readReg64 .x1) → (s.readReg64 .x2) = (t.readReg64 .x2) → (s.readReg64 .x3) = (t.readReg64 .x3) →
  ∃ left right, Execution b s left q ∧ Execution b t right q ∧ events b s q = events b t q

def Results (post : Word → State → State → Request → Prop) : Prop :=
  ∀ b s q, CallBoundary b s q →
    ∃ t, Execution b s t q ∧ post b s t q

def ReferenceClaim : Prop :=
  Results (fun _b s t q => ptr t = 0 ∧ t.mem = result s q ∧ FlagsResult s t q)
def ABIClaim : Prop :=
  Results (fun _b s t _q => ABI s t)
def MemoryClaim : Prop :=
  Results (fun _b s t _q => Footprint s t)
def TerminationClaim : Prop :=
  Results (fun b s t q => (events b s q).length ≤ 38 ∧
    ∀ u, Execution b s u q → u = t)
def DisclosureClaim : Prop :=
  Results (fun _b s t q => ptr t = 0 ∧ t.mem = result s q)
def EffectsClaim : Prop :=
  Results (fun _b s t q => ABI s t ∧ FlagsResult s t q ∧ t.mem = result s q)

def requirements : Discv5.Baseline.Requirements where
  image := Discv5.Baseline.arm64Image words
  reference := ReferenceClaim
  abi := ABIClaim
  memorySafety := MemoryClaim
  termination := TerminationClaim
  concurrency := MemoryClaim ∧ EffectsClaim
  publicTrace := PublicTraceClaim
  disclosure := DisclosureClaim
  timing := instructions.all timingSafe = true ∧ ScoreMeshLeave.ARM64.requirements.timing ∧ PublicTraceClaim
  effects := EffectsClaim

end Libp2p.MeshRemove.ARM64
