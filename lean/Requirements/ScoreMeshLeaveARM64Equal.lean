import Requirements.BehaviourPenaltyARM64Equal
import Requirements.HeapFreeARM64Equal
import Models.ScoreMeshLeaveARM64Contract

namespace Libp2p.ScoreMeshLeave.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open VarintLength.ARM64 (ambient)

def timingSafe : Instr → Bool
  | .ldr .W64 .X64 false _ (.Offset _ _) | .cbz .W64 false _ _
  | .tbz .W32 false _ 1 _ | .bCond .LS _ | .bCond .PL _
  | .addSubShift .W64 .SUB _ _ _ .LSL 0 | .addSubShift .W64 .SUBS _ _ _ .LSL 0
  | .ldrSimd .D64 _ (.Offset _ _) | .strSimd .D64 _ (.Offset _ _)
  | .fpCompare 1 1 0 0 0 | .fpDataProc2 1 0 3 1 0 | .fpDataProc2 1 0 0 0 0
  | .fpDataProc2 1 1 2 0 0 | .moveWide .W64 .MOVZ _ _ _ | .ret .lr => true
  | _ => false

def Execution (b : Word) (s t : State) (q : Request) := Segment b s (events b s q) t

def FlagsResult (s t : State) (q : Request) :=
  t.fpsr = finalFlags s.fpsr q

def PublicTraceClaim : Prop := ∀ b s t q,
  CallBoundary b s q → CallBoundary b t q →
  (s.readReg64 .x0) = (t.readReg64 .x0) → (s.readReg64 .x1) = (t.readReg64 .x1) → (s.readReg64 .x2) = (t.readReg64 .x2) → (s.readReg64 .x3) = (t.readReg64 .x3) →
  ∃ left right, Execution b s left q ∧ Execution b t right q ∧ events b s q = events b t q

def Results (post : Word → State → State → Request → Prop) : Prop :=
  ∀ b s q, CallBoundary b s q →
    ∃ t, Execution b s t q ∧ post b s t q

def ReferenceClaim : Prop :=
  Results (fun _b s t q => ptr t = 0 ∧ t.mem = result s q ∧ FlagsResult s t q)
def ABIClaim : Prop :=
  Results (fun _b s t _q => ABI s t)
def MemoryClaim : Prop :=
  Results (fun _b s t q => Footprint s t q)
def TerminationClaim : Prop :=
  Results (fun b s t q => (events b s q).length ≤ 25 ∧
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
  timing := instructions.all timingSafe = true ∧ PublicTraceClaim
  effects := EffectsClaim

end Libp2p.ScoreMeshLeave.ARM64
