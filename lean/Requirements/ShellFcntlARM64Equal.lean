import Models.ShellFcntlARM64Contract
namespace Libp2p.ShellFcntl.ARM64
open Arm64

def Output (s t : State) (prior mode : ShellFcntl.Flags) (last : Option (BitVec 32)) (rc err : BitVec 32) :=
  t.readReg64 .x0 = 0 ∧ t.mem.read64 (output s) = (reference (initial s) prior rc err).result ∧
  mode = (reference (initial s) prior rc err).flags ∧
  last = (reference (initial s) prior rc err).error

def Footprint (s t : State) :=
  ∀ x, ¬owned s x → t.mem.cells x = s.mem.cells x

def Bound (b : Word) (s v t : State) :=
  (before b s).length + 1 + (after b s).length ≤ 16 ∧
  ∀ z, Segment b v (after b s) z → z = t

def Results (post : Word → State → State → State → ShellFcntl.Flags → ShellFcntl.Flags → Option (BitVec 32) →
    BitVec 32 → BitVec 32 → Prop) : Prop :=
  ∀ b s prior, Boundary b s →
    ∃ u, Segment b s (before b s) u ∧ Ready b u ((initial s)) ∧
      (∀ w, Segment b s (before b s) w → w = u) ∧
      ∀ v rc err mode last, Reply u v rc err (initial s) prior mode last →
        ∃ t, Segment b v (after b s) t ∧ post b s v t prior mode last rc err

def ReferenceClaim := Results (fun _ s _ t p m l rc err => Output s t p m l rc err)
def ABIClaim := Results (fun _ s _ t _ _ _ _ _ => Preserved s t)
def MemoryClaim := Results (fun _ s _ t _ _ _ _ _ => Footprint s t)
def TerminationClaim := Results (fun b s v t _ _ _ _ _ => Bound b s v t)
def EffectsClaim := Results (fun _ s _ t p m l rc err =>
  Preserved s t ∧ Output s t p m l rc err ∧ Footprint s t)

def PublicTraceClaim : Prop :=
  Results (fun b s _ _ _ _ _ _ _ =>
    ∀ y : State, frame y = frame s → socketPtr y = socketPtr s →
      commandPtr y = commandPtr s → valuePtr y = valuePtr s → output y = output s →
      initial y = initial s →
      before b s = before b y ∧ (initial s) = (initial y) ∧ after b s = after b y)

def timingSafe : Instr → Bool
  | .stp .W64 _ _ _ | .ldp .W64 false _ _ _ | .str .X64 _ _
  | .addSubImm _ _ _ _ _ _ | .logicalShift .W32 .ORR _ _ _ .LSL 0
  | .moveWide _ .MOVZ _ _ _ | .cbz .W32 true _ _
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

end Libp2p.ShellFcntl.ARM64
