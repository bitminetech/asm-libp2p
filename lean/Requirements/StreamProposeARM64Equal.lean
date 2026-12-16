import Requirements.IdxDelARM64Equal
import Requirements.PBBytesARM64Equal
import Requirements.GSAllocARM64Equal
import Models.StreamProposeARM64Schedule

namespace Libp2p.StreamPropose.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open VarintLength.ARM64 (ambient)


def timingSafe (i : Instr) : Bool := StreamQueue.ARM64.timingSafe i || IdxDel.ARM64.timingSafe i

def PublicTraceClaim : Prop := ∀ b s t q bytes,
  CallBoundary b s q →
  let w := {q with bytes := bytes}
  q.bytes.length = bytes.length → CallBoundary b t w →
  ptr s = ptr t → arg s = arg t → s.sp = t.sp →
  SameTrace b s t q w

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
  Results (fun b s t q => Bounded b s t q ∧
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
    GsProposal.ARM64.requirements.timing ∧ StreamMsOut.ARM64.requirements.timing ∧
    StreamMsProto.ARM64.requirements.timing ∧ PublicTraceClaim
  effects := EffectsClaim

end Libp2p.StreamPropose.ARM64
