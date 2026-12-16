import Requirements.PBBytesARM64Equal
import Requirements.GSAllocARM64Equal
import Models.StreamQueueARM64Schedule

namespace Libp2p.StreamQueue.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open VarintLength.ARM64 (ambient)


def timingSafe : Instr → Bool
  | .str .X64 _ (.Offset _ _) | .cbz .W64 true _ _ | .bl _
  | .stp .W64 _ _ _ | .ldp .W64 false _ _ _ => true
  | i => PBBytes.ARM64.timingSafe i || GSAlloc.ARM64.timingSafe i

def PublicTraceClaim : Prop := ∀ base s t q bytes,
  CallBoundary base s q →
  let w := {q with bytes := bytes}
  q.count = bytes.length → src s = src t → CallBoundary base t w →
  ptr s = ptr t → arg s = arg t → s.sp = t.sp →
  ∃ left right, Run base s left q ∧ Run base t right w ∧ events base s q = events base t w

def Results (post : Word → State → State → Request → Prop) : Prop :=
  ∀ b s q, CallBoundary b s q →
    ∃ t, Run b s t q ∧ post b s t q

def ReferenceClaim : Prop :=
  Results (fun b s t q => ptr t = status q ∧ t.mem = result b s q ∧
    Correct q)
def ABIClaim : Prop :=
  Results (fun _b s t _q => Preserved s t)
def MemoryClaim : Prop :=
  Results (fun _b s t q => Footprint s t q)
def TerminationClaim : Prop :=
  Results (fun b s t q => (events b s q).length ≤ 2640 + 6*q.count ∧
    ∀ u, Run b s u q → u = t)
def DisclosureClaim : Prop :=
  Results (fun b s t q => ptr t = status q ∧ t.mem = result b s q)
def EffectsClaim : Prop :=
  Results (fun b s t q => Preserved s t ∧ t.mem = result b s q)

def requirements : Discv5.Baseline.Requirements where
  image := Discv5.Baseline.arm64Image words
  reference := ReferenceClaim
  abi := ABIClaim
  memorySafety := MemoryClaim
  termination := TerminationClaim
  concurrency := MemoryClaim ∧ EffectsClaim
  publicTrace := PublicTraceClaim
  disclosure := DisclosureClaim
  timing := instructions.all timingSafe = true ∧
    GSAlloc.ARM64.requirements.timing ∧ PublicTraceClaim
  effects := EffectsClaim

end Libp2p.StreamQueue.ARM64
