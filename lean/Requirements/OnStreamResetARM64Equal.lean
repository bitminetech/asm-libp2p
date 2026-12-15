import Requirements.HeapFreeARM64Equal
import Models.OnStreamResetARM64Run
import Requirements.StreamResetARM64Equal
import Requirements.OnStreamCloseARM64Equal

namespace Libp2p.OnStreamReset.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open VarintLength.ARM64 (ambient)


def timingSafe (i : Instr) := OnStreamClose.ARM64.timingSafe i || StreamReset.ARM64.timingSafe i

def PublicTraceClaim : Prop := ∀ base s t q,
  CallBoundary base s q → CallBoundary base t q →
  ptr s = ptr t → arg s = arg t → s.sp = t.sp →
  ∃ left right, Run base s left q ∧ Run base t right q ∧ events base s q = events base t q

def Results (post : Word → State → State → Request → Prop) : Prop :=
  ∀ b s q, CallBoundary b s q →
    ∃ t, Run b s t q ∧ post b s t q

def ReferenceClaim : Prop :=
  Results (fun b s t q => ptr t = 0 ∧ t.mem = result b s q ∧ Outcome q)
def ABIClaim : Prop :=
  Results (fun _b s t _q => Preserved s t)
def ChildSafe (b : Word) (s : State) (xs : List StreamReset.Node) :=
  ∀ h ∈ xs, ∀ u, ptr u = ptr s → arg u = StreamReset.ARM64.frame s+24 → HeapFree.ARM64.Safe u h (StreamReset.ARM64.middle b s h)

def MemoryClaim : Prop :=
  Results (fun b s t q => Footprint s t q ∧
    (found q → ChildSafe (b+464) (seed b s q) q.reset.nodes))
def TerminationClaim : Prop :=
  Results (fun b s t q => (events b s q).length ≤ 48 + 942*q.reset.nodes.length ∧
    (found q → ∀ h ∈ q.reset.nodes, (HeapFree.reference h).length ≤ 108) ∧
    ∀ u, Run b s u q → u = t)
def DisclosureClaim : Prop :=
  Results (fun b s t q => ptr t = 0 ∧ t.mem = result b s q)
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
  timing := instructions.all timingSafe = true ∧ StreamReset.ARM64.instructions.all StreamReset.ARM64.timingSafe = true ∧ HeapFree.ARM64.instructions.all HeapFree.ARM64.timingSafe = true ∧ PublicTraceClaim
  effects := EffectsClaim

end Libp2p.OnStreamReset.ARM64
