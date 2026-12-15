import Requirements.HeapFreeARM64Equal
import Models.IdxDelARM64Schedule

namespace Libp2p.IdxDel.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open VarintLength.ARM64 (ambient)


def timingSafe : Instr → Bool
  | .ldr .W64 .X64 false _ (.Offset _ _) | .ldr .W32 .W32 false _ (.RegOffset _ _ .UXTX 2)
  | .str .W32 _ (.RegOffset _ _ .UXTX 2) | .cbz .W64 false _ _ | .bCond .NE _ | .b _
  | .addSubShift .W64 .ADD _ _ _ .LSL _ | .addSubShift .W64 .SUBS _ _ _ .LSL 0
  | .addSubImm .W64 .SUB _ _ _ false | .addSubImm .W64 .ADD _ _ _ false
  | .addSubImm .W64 .SUBS _ _ _ false | .moveWide .W64 .MOVZ _ _ _ | .ret .lr
  | .bitfield .W64 .UBFM _ _ 63 63 | .condSelect .W64 .CSEL _ _ _ .CS
  | .ldr .W32 .B8 false _ (.Offset _ _) | .bCond .HI _ | .bCond .LS _ | .bCond .EQ _
  | .moveWide .W64 .MOVK _ _ _ | .dataProc3 .W64 .MADD _ _ _ _
  | .logicalShift .W64 .ORR _ _ _ .LSL 0 | .logicalShift .W64 .EOR _ _ _ .LSL 0 => true
  | _ => false

def PublicTraceClaim : Prop := ∀ base s t q,
  CallBoundary base s q → CallBoundary base t q →
  ptr s = ptr t → arg s = arg t → input s = input t →
  ∃ left right, Run base s left q ∧ Run base t right q ∧ events base s q = events base t q

def Results (post : Word → State → State → Request → Prop) : Prop :=
  ∀ b s q, CallBoundary b s q →
    ∃ t, Run b s t q ∧ post b s t q

def ReferenceClaim : Prop :=
  Results (fun _b s t q => ptr t = 0 ∧ t.mem = result s q ∧
    ((∀ x ∈ q.entries, x.index ≠ q.target.index) → t.mem = s.mem))
def ABIClaim : Prop :=
  Results (fun _b s t _q => Preserved s t)
def MemoryClaim : Prop :=
  Results (fun _b s t q => Footprint s t q)
def TerminationClaim : Prop :=
  Results (fun b s t q => (events b s q).length ≤ 1000 * q.slots ∧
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

end Libp2p.IdxDel.ARM64
