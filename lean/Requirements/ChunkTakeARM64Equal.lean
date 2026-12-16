import Requirements.HeapFreeARM64Equal
import Models.ChunkTakeARM64Contract

namespace Libp2p.ChunkTake.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open VarintLength.ARM64 (ambient)


def timingSafe : Instr → Bool
  | .ldr .W64 .X64 false _ (.Offset _ _) | .str .X64 _ (.Offset _ _)
  | .logicalImm .W64 .ANDS _ _ _ | .bCond _ _ | .b _ | .bitfield .W64 .UBFM _ _ _ _
  | .addSubImm .W64 .SUBS _ _ _ false | .addSubImm .W64 .ADDS _ _ _ false
  | .addSubShift .W64 .SUBS _ _ _ .LSL 0 | .moveWide .W64 .MOVZ _ _ _
  | .dataProc3 .W64 .MADD _ _ _ _ | .str .W32 _ (.Offset _ _) | .addSubShift .W64 .ADD _ _ _ .LSL 0
  | .addSubImm .W64 .ADD _ _ _ false | .addSubImm .W64 .SUB _ _ _ false
  | .ldr .W32 .B8 false _ (.Offset _ _) | .str .B8 _ (.Offset _ _)
  | .cbz .W64 false _ _ | .logicalShift .W64 .ORR _ _ _ .LSL 0
  | .addSubShift .W64 .SUB _ _ _ .LSL 0
  | .stp .W64 _ _ (.PreIndex .sp _)
  | .ldp .W64 false _ _ (.PostIndex .sp _) | .bl _ | .ret .lr => true
  | _ => false

def PublicTraceClaim : Prop := ∀ base s t q,
  CallBoundary base s q → CallBoundary base t q →
  ptr s = ptr t → arg s = arg t → s.sp = t.sp → dst s = dst t →
  ∃ left right, Run base s left q ∧ Run base t right q ∧ events base s q = events base t q

def Results (post : Word → State → State → Request → Prop) : Prop :=
  ∀ b s q, CallBoundary b s q →
    ∃ t, Run b s t q ∧ post b s t q

def ReferenceClaim : Prop :=
  Results (fun _b s t q => ptr t = 0 ∧ t.mem = result s q ∧ Outcome q ∧ HeapFree.Outcome q.heap)
def ABIClaim : Prop :=
  Results (fun _b s t _q => Preserved s t)
def MemoryClaim : Prop :=
  Results (fun b s t q => Footprint s t q ∧
    (complete q → ∀ u, ptr u = ptr s → arg u = arg s → HeapFree.ARM64.Safe u q.heap (middle b s q)))
def TerminationClaim : Prop :=
  Results (fun b s t q => (events b s q).length ≤ 980 + 8*(count q).toNat ∧ (HeapFree.reference q.heap).length ≤ 108 ∧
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

end Libp2p.ChunkTake.ARM64
