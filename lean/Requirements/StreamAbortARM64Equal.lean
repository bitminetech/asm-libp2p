import Requirements.HeapFreeARM64Equal
import Models.StreamAbortARM64Contract

namespace Libp2p.StreamAbort.ARM64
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
  | .tbz .W32 false _ _ _ | .cbz .W64 true _ _ | .bCond .NE _ | .bCond .CC _
  | .addSubImm .W64 .SUBS _ _ _ false | .addSubShift .W64 .SUB _ _ _ .LSL 0 => true
  | _ => false

def PublicTraceClaim : Prop := ∀ base s t q,
  CallBoundary base s q → CallBoundary base t q →
  ptr s = ptr t → arg s = arg t → s.sp = t.sp → actions s = actions t →
  ∃ left right, Run base s left q ∧ Run base t right q ∧ events base s q = events base t q

def Results (post : Word → State → State → Request → Prop) : Prop :=
  ∀ b s q, CallBoundary b s q →
    ∃ t, Run b s t q ∧ post b s t q

def ReferenceClaim : Prop :=
  Results (fun b s t q => ptr t = 0 ∧ Outcome q ∧ t.mem = result b s q)
def ABIClaim : Prop :=
  Results (fun _b s t _q => Preserved s t)
def MemoryClaim : Prop :=
  Results (fun b s t q => Footprint s t q ∧
    Discv5.Baseline.Equal StreamReset.ARM64.requirements ∧
    ∀ h ∈ q.reset.nodes, ∀ u, ptr u = ptr s → arg u = StreamReset.ARM64.frame (nested b s q)+24 →
      HeapFree.ARM64.Safe u h (StreamReset.ARM64.middle (b+176) (nested b s q) h))
def TerminationClaim : Prop :=
  Results (fun b s t q => (events b s q).length ≤ 65 + 942*q.reset.nodes.length ∧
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
  timing := instructions.all timingSafe = true ∧ StreamReset.ARM64.requirements.timing ∧ PublicTraceClaim
  effects := EffectsClaim

end Libp2p.StreamAbort.ARM64
