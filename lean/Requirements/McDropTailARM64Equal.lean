import Requirements.IdxDelARM64Equal
import Requirements.HeapFreeARM64Equal
import Models.McDropTailARM64Schedule

namespace Libp2p.McDropTail.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open VarintLength.ARM64 (ambient)


def timingSafe : Instr → Bool
  | .str .X64 _ (.Offset _ _) | .cbz .W64 true _ _ | .bl _
  | .stp .W64 _ _ _ | .ldp .W64 false _ _ _ => true
  | i => IdxDel.ARM64.timingSafe i

def PublicTraceClaim : Prop := ∀ base s t q,
  CallBoundary base s q → CallBoundary base t q →
  ptr s = ptr t → arg s = arg t → s.sp = t.sp →
  ∃ left right, Run base s left q ∧ Run base t right q ∧ events base s q = events base t q

def Results (post : Word → State → State → Request → Prop) : Prop :=
  ∀ b s q, CallBoundary b s q →
    ∃ t, Run b s t q ∧ post b s t q

def ReferenceClaim : Prop :=
  Results (fun b s t q => ptr t = 0 ∧ t.mem = result b s q ∧
    (q.used = 0 → t.mem = saved s))
def ABIClaim : Prop :=
  Results (fun _b s t _q => Preserved s t)
def MemoryClaim : Prop :=
  Results (fun _b s t q => Footprint s t q)
def TerminationClaim : Prop :=
  Results (fun b s t q => (events b s q).length ≤ 960 + 1000 * q.del.slots ∧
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
  timing := instructions.all timingSafe = true ∧
    IdxDel.ARM64.instructions.all IdxDel.ARM64.timingSafe = true ∧
    HeapFree.ARM64.requirements.timing ∧ PublicTraceClaim
  effects := EffectsClaim

end Libp2p.McDropTail.ARM64
