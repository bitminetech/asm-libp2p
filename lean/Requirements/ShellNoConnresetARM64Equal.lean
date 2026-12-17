import Models.ShellNoConnresetARM64Contract
namespace Libp2p.ShellNoConnreset.ARM64
open Arm64

def Output (t : State) (prior mode : Bool) (last : Option (BitVec 32)) (rc err : BitVec 32) :=
  t.readReg64 .x0 = (reference prior rc err).status ∧ mode = (reference prior rc err).reportUnreachable ∧
  last = (reference prior rc err).error

def Footprint (s t : State) :=
  ∀ x, ¬privateBytes s x → t.mem.cells x = s.mem.cells x

def Bound (b : Word) (s v t : State) (rc : BitVec 32) :=
  (before b s).length + 1 + (after b s rc).length ≤ 21 ∧
  ∀ z, Segment b v (after b s rc) z → z = t

def Results (post : Word → State → State → State → Bool → Bool → Option (BitVec 32) →
    BitVec 32 → BitVec 32 → Prop) : Prop :=
  ∀ b s prior, Boundary b s →
    ∃ u, Segment b s (before b s) u ∧ Ready b u (request (initial s)) ∧
      (∀ w, Segment b s (before b s) w → w = u) ∧
      ∀ v rc err mode last, Reply u v rc err prior mode last →
        ∃ t, Segment b v (after b s rc) t ∧ post b s v t prior mode last rc err

def ReferenceClaim := Results (fun _ _ _ t p m l rc err => Output t p m l rc err)
def ABIClaim := Results (fun _ s _ t _ _ _ _ _ => Preserved s t)
def MemoryClaim := Results (fun _ s _ t _ _ _ _ _ => Footprint s t)
def TerminationClaim := Results (fun b s v t _ _ _ rc _ => Bound b s v t rc)
def EffectsClaim := Results (fun _ s _ t p m l rc err =>
  Preserved s t ∧ Output t p m l rc err ∧ Footprint s t)

def PublicTraceClaim : Prop :=
  Results (fun b s _ _ _ _ _ rc _ =>
    ∀ y : State, y.sp = s.sp → y.readReg64 .x0 = s.readReg64 .x0 → initial y = initial s →
      before b s = before b y ∧ request (initial s) = request (initial y) ∧ after b s rc = after b y rc)

def timingSafe : Instr → Bool
  | .stp .W64 _ _ _ | .ldp .W64 false _ _ _ | .str .X64 _ _
  | .addSubImm _ _ _ _ _ _ | .logicalShift .W64 .ORR _ _ _ .LSL 0
  | .moveWide _ .MOVZ _ _ _ | .condSelect .W64 .CSEL _ _ _ .EQ
  | .ldr .W64 .X64 false _ _ | .moveWide .W64 .MOVK _ _ _
  | .bl _ | .ret .lr => true
  | _ => false

def requirements : Discv5.Baseline.Requirements where
  image := Discv5.Baseline.arm64Image words
  reference := ReferenceClaim
  abi := ABIClaim
  memorySafety := MemoryClaim
  termination := TerminationClaim
  concurrency := MemoryClaim ∧ EffectsClaim
  publicTrace := PublicTraceClaim
  disclosure := ReferenceClaim ∧ MemoryClaim
  timing := instructions.all timingSafe = true ∧ PublicTraceClaim
  effects := EffectsClaim

end Libp2p.ShellNoConnreset.ARM64
