import Requirements.QFinNotifyARM64Equal
import Requirements.HeapFreeARM64Equal
import Models.QFinARM64Contract

namespace Libp2p.QFin.ARM64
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
  | .b _ | .moveWide .W64 .MOVZ _ _ _ | .ret .lr => true
  | _ => false

def PublicTraceClaim : Prop := ∀ base s t q,
  CallBoundary base s q → CallBoundary base t q →
  ptr s = ptr t → arg s = arg t → input s = input t →
  ∃ left right, Run base s left q ∧ Run base t right q ∧ events base s q = events base t q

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
  Results (fun b s t q => (events b s q).length ≤ 60 ∧
    ∀ u, Run b s u q → u = t)
def DisclosureClaim : Prop :=
  Results (fun _b s t q => ptr t = status q ∧ t.mem = result s q)
def EffectsClaim : Prop :=
  Results (fun _b s t q => Preserved s t ∧ t.mem = result s q)

def requirements : Discv5.Baseline.Requirements where
  image := Discv5.Baseline.arm64Image words
    ++ QFinNotify.ARM64.requirements.image
  reference := ReferenceClaim
  abi := ABIClaim
  memorySafety := MemoryClaim
  termination := TerminationClaim
  concurrency := MemoryClaim ∧ EffectsClaim
  publicTrace := PublicTraceClaim
  disclosure := DisclosureClaim
  timing := instructions.all timingSafe = true ∧ QFinNotify.ARM64.instructions.all QFinNotify.ARM64.timingSafe = true ∧ PublicTraceClaim
  effects := EffectsClaim

end Libp2p.QFin.ARM64
