import Requirements.HeapFreeARM64Equal
import Models.PBBytesARM64Contract

namespace Libp2p.PBBytes.ARM64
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
  | .bitfield .W64 .UBFM _ _ _ _ | .cbz .W64 false _ _ | .logicalShift .W64 .ORR _ _ _ .LSL 0
  | .ldr .W32 .B8 false _ (.Offset _ _) | .str .B8 _ (.Offset _ _) | .addSubImm .W64 .SUB _ _ _ false
  | .b _ | .moveWide .W64 .MOVZ _ _ _ | .ret .lr => true
  | _ => false

def PublicTraceClaim : Prop := ∀ base s t q w,
  CallBoundary base s q → CallBoundary base t w → Public q w →
  ptr s = ptr t → arg s = arg t → input s = input t → out s = out t →
  ∃ left right, Run base s left q ∧ Run base t right w ∧ events base s q = events base t w

def Results (post : Word → State → State → Request → Prop) : Prop :=
  ∀ b s q, CallBoundary b s q →
    ∃ t, Run b s t q ∧ post b s t q

def ReferenceClaim : Prop :=
  Results (fun _b s t q => ptr t = 0 ∧ t.mem = result s q ∧ (reference q).length = q.total)
def ABIClaim : Prop :=
  Results (fun _b s t _q => Preserved s t)
def MemoryClaim : Prop :=
  Results (fun _b s t q => Footprint s t q)
def TerminationClaim : Prop :=
  Results (fun b s t q => (events b s q).length ≤ 200 + 8*q.count ∧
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
  timing := instructions.all timingSafe = true ∧ PublicTraceClaim
  effects := EffectsClaim

end Libp2p.PBBytes.ARM64
