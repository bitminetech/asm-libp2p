import Models.CandidatesARM64Route

namespace Libp2p.Candidates.ARM64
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
  | .addSubShift .W64 .SUBS _ _ _ .LSL 0 | .bCond .CS _ | .cbz .W64 false _ _ | .cbz .W64 true _ _ | .bCond .NE _ | .bCond .CC _
  | .addSubImm .W64 .SUBS _ _ _ false | .addSubShift .W64 .SUB _ _ _ .LSL 0 => true
  | .ldr .W32 .B8 false _ (.RegOffset _ _ .UXTX 0) | .str .B8 _ (.RegOffset _ _ .UXTX 0)
  | .logicalImm .W64 .AND _ _ _ | .dataProc2 .W64 .LSLV _ _ _ | .tbz .W32 true _ 7 _ => true
  | .bitfield .W64 .UBFM _ _ 3 63 => true
  | .dataProc3 .W64 .MADD _ _ _ _ | .str .B8 _ (.Offset _ _) | .addSubImm .W64 .SUB _ _ _ false => true
  | .ldr .W32 .W32 false _ (.RegOffset _ _ .UXTX 2) | .str .W32 _ (.RegOffset _ _ .UXTX 2) => true
  | .ldr .W32 .W32 false _ (.Offset _ _) | .logicalImm .W64 .ORR _ _ _ => true
  | _ => false

def Run (b : Word) (s t : State) (_q : Request) :=
  ∃ trace, Segment b s trace t ∧ t.pc = s.readReg64 .lr

def PublicTraceClaim : Prop := ∀ b s t q,
  CallBoundary b s q → CallBoundary b t q →
  ptr s = ptr t → arg s = arg t → peers s = peers t → column s = column t →
  ∃ x y, Run b s x q ∧ Run b t y q ∧
    Segment b s (events b s q) x ∧ Segment b t (events b t q) y ∧
    events b s q = events b t q

def Results (post : Word → State → State → Request → Prop) : Prop :=
  ∀ b s q, CallBoundary b s q →
    ∃ t, Run b s t q ∧ post b s t q

def Output (s t : State) (q : Request) :=
  t.mem.read64 (arg s) = word (reference q).length ∧
  Contents t.mem.read32 (ptr s) (reference q) ∧ Footprint s t q

def ReferenceClaim : Prop :=
  Results (fun _b s t q => peers t = 0 ∧ Output s t q)
def ABIClaim : Prop :=
  Results (fun _b s t _q => Preserved s t)
def MemoryClaim : Prop :=
  Results (fun _b s t q => Footprint s t q)
def TerminationClaim : Prop :=
  Results (fun b s t q => (∀ u, Run b s u q → u = t) ∧
    Segment b s (events b s q) t ∧ (events b s q).length ≤ 10 + 96 * q.count)
def DisclosureClaim : Prop :=
  Results (fun _b s t q => peers t = 0 ∧ Output s t q)
def EffectsClaim : Prop :=
  Results (fun _b s t q => Preserved s t ∧ Output s t q)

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

end Libp2p.Candidates.ARM64
