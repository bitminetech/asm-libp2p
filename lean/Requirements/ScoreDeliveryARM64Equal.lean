import Requirements.BehaviourPenaltyARM64Equal
import Requirements.HeapFreeARM64Equal
import Models.ScoreDeliveryARM64Contract

namespace Libp2p.ScoreDelivery.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open VarintLength.ARM64 (ambient)

def timingSafe : Instr → Bool
  | .ldr .W64 .X64 false _ (.Offset _ _) | .str .X64 _ (.Offset _ _)
  | .addSubShift .W64 .ADD _ _ _ .LSL 0 | .addSubShift .W64 .SUB _ _ _ .LSL 0
  | .addSubImm .W64 .ADD _ _ _ false | .addSubImm .W64 .SUBS _ _ _ false
  | .tbz .W32 _ _ _ _ | .logicalImm .W64 .AND _ _ _ | .logicalImm .W64 .ORR _ _ _
  | .bCond .EQ _ | .bCond .HI _ | .bCond .CC _
  | .bCond .NE _ | .logicalImm .W64 .ANDS _ _ _ | .addSubShift .W64 .SUBS _ _ _ .LSL 0
  | .ldr .W32 .B8 false _ (.RegOffset _ _ .UXTX 0) | .str .B8 _ (.RegOffset _ _ .UXTX 0)
  | .bCond .CS _ | .logicalShift .W32 .ORR _ _ _ .LSL 0 | .dataProc3 .W64 .MADD _ _ _ _
  | .bitfield .W64 .UBFM _ _ 32 63
  | .cbz .W64 false _ _ | .ldr .W32 .W32 false _ (.RegOffset _ _ .UXTX 2)
  | .bitfield .W64 .UBFM _ _ 32 31 | .logicalShift .W64 .ORR _ _ _ .LSL 0
  | .ldrSimd .D64 _ (.Offset _ _) | .strSimd .D64 _ (.Offset _ _)
  | .fpImm 1 112 2 | .fpDataProc2 1 2 2 0 0 | .fpDataProc2 1 1 5 0 0
  | .b _ | .moveWide .W64 .MOVZ _ _ _ | .ret .lr => true
  | _ => false

def Execution (b : Word) (s t : State) (q : Request) := Segment b s (events b s q) t

def FlagsResult (s t : State) (q : Request) :=
  t.fpsr = flags .arm64 raiseBits q s.fpsr

def PublicTraceClaim : Prop := ∀ base s t q,
  CallBoundary base s q → CallBoundary base t q →
  ptr s = ptr t → arg s = arg t →
  ∃ left right, Execution base s left q ∧ Execution base t right q ∧ events base s q = events base t q

def Results (post : Word → State → State → Request → Prop) : Prop :=
  ∀ b s q, CallBoundary b s q →
    ∃ t, Execution b s t q ∧ post b s t q

def ReferenceClaim : Prop :=
  Results (fun _b s t q => ptr t = 0 ∧ t.mem = result s q ∧ FlagsResult s t q ∧ Outcome q)
def ABIClaim : Prop :=
  Results (fun _b s t _q => ABI s t)
def MemoryClaim : Prop :=
  Results (fun _b s t q => Footprint s t q)
def TerminationClaim : Prop :=
  Results (fun b s t q => (events b s q).length ≤ 38 ∧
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

end Libp2p.ScoreDelivery.ARM64
