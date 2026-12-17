import Models.ShellWsaStartARM64Contract
namespace Libp2p.ShellWsaStart.ARM64
open Arm64

def Output (s t : State) (refs more : Nat) (rc : BitVec 32) :=
  t.readReg64 .x0 = (reference refs rc).status ∧
  t.mem.read64 (field s) = (reference refs rc).started ∧
  more = (reference refs rc).references

def Footprint (s t : State) (rc : BitVec 32) :=
  ∀ x, ¬privateBytes s x →
    (rc ≠ 0 ∨ ¬PeerRelease.ARM64.Contains (field s) 8 x) →
    t.mem.cells x = s.mem.cells x

def Bound (b : Word) (s v t : State) (rc : BitVec 32) :=
  (before b s).length + 1 + (after b s rc).length ≤ 19 ∧
  ∀ z, Segment b v (after b s rc) z → z = t

/-- The wrapper reaches WSAStartup before receiving a native result. The
    continuation must work for every permitted result and volatile state. -/
def Results (post : Word → State → State → State → Nat → Nat → BitVec 32 → Prop) : Prop :=
  ∀ b s refs, Boundary b s →
    ∃ u, Segment b s (before b s) u ∧ Ready b u (request (data s)) ∧
      (∀ w, Segment b s (before b s) w → w = u) ∧
      ∀ v rc more, Reply u v rc refs more →
        ∃ t, Segment b v (after b s rc) t ∧ post b s v t refs more rc

def ReferenceClaim := Results (fun _ s _ t refs more rc => Output s t refs more rc)
def ABIClaim := Results (fun _ s _ t _ _ _ => Preserved s t)
def MemoryClaim := Results (fun _ s _ t _ _ rc => Footprint s t rc)
def TerminationClaim := Results (fun b s v t _ _ rc => Bound b s v t rc)
def EffectsClaim := Results (fun _ s _ t refs more rc =>
  Preserved s t ∧ Output s t refs more rc ∧ Footprint s t rc)

def PublicTraceClaim : Prop :=
  Results (fun b s _ _ _ _ rc =>
    ∀ y : State, y.sp = s.sp → y.readReg64 .x0 = s.readReg64 .x0 →
      before b s = before b y ∧ request (data s) = request (data y) ∧ after b s rc = after b y rc)

def timingSafe : Instr → Bool
  | .stp .W64 _ _ _ | .ldp .W64 false _ _ _ | .str .X64 _ _
  | .addSubImm _ _ _ _ _ _ | .logicalShift .W64 .ORR _ _ _ .LSL 0
  | .moveWide _ .MOVZ _ _ _ | .cbz .W32 true _ _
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

end Libp2p.ShellWsaStart.ARM64
