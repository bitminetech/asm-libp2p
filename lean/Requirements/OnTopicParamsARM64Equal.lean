import Requirements.HeapFreeARM64Equal
import Models.OnTopicParamsARM64Contract

namespace Libp2p.OnTopicParams.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open VarintLength.ARM64 (ambient)


def timingSafe : Instr → Bool
  | .ldr .W64 .X64 false _ (.Offset _ _) | .str .X64 _ (.Offset _ _)
  | .cbz .W64 _ _ _ | .addSubImm .W64 .ADDS _ _ _ false | .addSubImm .W64 .SUBS _ _ _ false
  | .ldr .W64 .X64 false _ (.RegOffset _ _ .UXTX 0) | .str .X64 _ (.RegOffset _ _ .UXTX 0)
  | .bCond .NE _ | .bCond .EQ _ | .b _
  | .addSubShift .W64 .ADD _ _ _ .LSL 0 | .addSubShift .W64 .SUBS .xzr _ _ .LSL 0
  | .ldr .W32 .B8 false _ (.Offset _ _) | .addSubShift .W64 .SUB _ _ _ .LSL 0
  | .addSubImm .W64 .ADD _ _ _ false | .addSubImm .W64 .SUB _ _ _ false
  | .dataProc3 .W64 .MADD _ _ _ .xzr | .moveWide .W64 .MOVZ _ _ _ | .moveWide .W64 .MOVN _ _ _ | .ret .lr => true
  | .logicalImm .W64 .ORR _ _ _ => true
  | _ => false

def PublicTraceClaim : Prop := ∀ base s t q,
  CallBoundary base s q → CallBoundary base t q →
  ptr s = ptr t → arg s = arg t → input s = input t →
  ∃ left right, Run base s left q ∧ Run base t right q ∧ searchEvents base s q = searchEvents base t q ∧ events base s q = events base t q

def Results (post : Word → State → State → Request → Prop) : Prop :=
  ∀ b s q, CallBoundary b s q →
    ∃ t, Run b s t q ∧ post b s t q

def ReferenceClaim : Prop :=
  Results (fun _b s t q => ptr t = status q ∧ t.mem = result s q ∧ Outcome q)
def ABIClaim : Prop :=
  Results (fun _b s t _q => Preserved s t)
def MemoryClaim : Prop :=
  Results (fun _b s t q => Footprint s t q)
def TerminationClaim : Prop :=
  Results (fun b s t q => (searchEvents b s q).length + (events b s q).length ≤
    (10 * q.count + 21) * q.entries.length + 400 ∧
    ∀ u, Run b s u q → u = t)
def DisclosureClaim : Prop :=
  Results (fun _b s t q => ptr t = status q ∧ t.mem = result s q)
def EffectsClaim : Prop :=
  Results (fun _b s t q => Preserved s t ∧ t.mem = result s q)

def requirements : Discv5.Baseline.Requirements where
  image := Discv5.Baseline.arm64Image (TopicGet.Scan.ARM64.words ++ words)
  reference := ReferenceClaim
  abi := ABIClaim
  memorySafety := MemoryClaim
  termination := TerminationClaim
  concurrency := MemoryClaim ∧ EffectsClaim
  publicTrace := PublicTraceClaim
  disclosure := DisclosureClaim
  timing := (TopicGet.Scan.ARM64.instructions ++ instructions).all timingSafe = true ∧ PublicTraceClaim
  effects := EffectsClaim

end Libp2p.OnTopicParams.ARM64
