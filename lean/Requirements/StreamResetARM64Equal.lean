import Requirements.HeapFreeARM64Equal
import Models.StreamResetARM64Contract

namespace Libp2p.StreamReset.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open VarintLength.ARM64 (ambient)


def timingSafe : Instr → Bool
  | .ldr .W64 .X64 false _ (.Offset _ _) | .str .X64 _ (.Offset _ _)
  | .str .W32 _ (.Offset _ _) | .addSubShift .W64 .ADD _ _ _ .LSL 0
  | .addSubImm .W64 .ADD _ _ _ false | .stp .W64 _ _ (.PreIndex .sp _)
  | .ldp .W64 false _ _ (.PostIndex .sp _) | .bl _ | .ldr .W64 .X64 false _ (.UnscaledOffset _ _)
  | .addSubImm .W64 .ADDS _ _ _ false | .bCond .EQ _
  | .logicalShift .W64 .ORR _ _ _ .LSL 0 | .logicalShift .W64 .AND _ _ _ .LSL 0
  | .b _ | .moveWide .W64 .MOVN _ _ _ | .moveWide .W64 .MOVZ _ _ _ | .ret .lr => true
  | _ => false

def PublicTraceClaim : Prop := ∀ base s t q,
  CallBoundary base s q → CallBoundary base t q →
  ptr s = ptr t → arg s = arg t → s.sp = t.sp →
  ∃ left right, Run base s left q ∧ Run base t right q ∧ events base s q = events base t q

def Results (post : Word → State → State → Request → Prop) : Prop :=
  ∀ b s q, CallBoundary b s q →
    ∃ t, Run b s t q ∧ post b s t q

def ReferenceClaim : Prop :=
  Results (fun _b s t q => ptr t = 0 ∧ t.mem = result s q ∧ Outcome q)
def ABIClaim : Prop :=
  Results (fun _b s t _q => Preserved s t)
def MemoryClaim : Prop :=
  Results (fun b s t q => Footprint s t q ∧
    ∀ h ∈ q.nodes, ∀ u, ptr u = ptr s → arg u = frame s+24 → HeapFree.ARM64.Safe u h (middle b s h))
def TerminationClaim : Prop :=
  Results (fun b s t q => (events b s q).length ≤ 20 + 942*q.nodes.length ∧
    (∀ h ∈ q.nodes, (HeapFree.reference h).length ≤ 108) ∧
    ∀ u, Run b s u q → u = t)
def DisclosureClaim : Prop :=
  Results (fun _b s t q => ptr t = 0 ∧ t.mem = result s q)
def EffectsClaim : Prop :=
  Results (fun _b s t q => Preserved s t ∧ t.mem = result s q)

def requirements : Discv5.Baseline.Requirements where
  image := Discv5.Baseline.arm64Image words
  reference := ReferenceClaim
  abi := ABIClaim
  memorySafety := MemoryClaim
  termination := TerminationClaim
  concurrency := MemoryClaim ∧ EffectsClaim
  publicTrace := PublicTraceClaim
  disclosure := DisclosureClaim
  timing := instructions.all timingSafe = true ∧ HeapFree.ARM64.instructions.all HeapFree.ARM64.timingSafe = true ∧ PublicTraceClaim
  effects := EffectsClaim

end Libp2p.StreamReset.ARM64
