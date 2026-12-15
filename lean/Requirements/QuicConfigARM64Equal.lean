import Requirements.HeapFreeARM64Equal
import Models.QuicConfigARM64Contract

namespace Libp2p.QuicConfig.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open VarintLength.ARM64 (ambient)


def timingSafe : Instr → Bool
  | .ldr .W64 .X64 false _ (.Offset _ _) | .str .X64 _ (.Offset _ _)
  | .moveWide .W64 .MOVZ _ _ _ | .logicalImm .W64 .AND _ _ _
  | .addSubImm .W64 .ADD _ _ _ true | .bitfield .W64 .UBFM _ _ 1 63 | .ret .lr => true
  | _ => false

def PublicTraceClaim : Prop := ∀ base s t q u,
  CallBoundary base s q → CallBoundary base t u →
  ptr s = ptr t → arg s = arg t →
  ∃ left right, Run base s left q ∧ Run base t right u ∧ events base s = events base t

def Results (post : Word → State → State → Request → Prop) : Prop :=
  ∀ b s q, CallBoundary b s q →
    ∃ t, Run b s t q ∧ post b s t q

def ReferenceClaim : Prop :=
  Results (fun _b s t q => ptr t = 0#64 ∧ t.mem = result s q ∧ Outcome q)
def ABIClaim : Prop :=
  Results (fun _b s t _q => Preserved s t)
def MemoryClaim : Prop :=
  Results (fun _b s t q => Footprint s t q)
def TerminationClaim : Prop :=
  Results (fun b s t q => (events b s).length ≤ 48 ∧
    ∀ u, Run b s u q → u = t)
def DisclosureClaim : Prop :=
  Results (fun _b s t q => ptr t = 0#64 ∧ t.mem = result s q)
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
  timing := instructions.all timingSafe = true ∧ PublicTraceClaim
  effects := EffectsClaim

end Libp2p.QuicConfig.ARM64
