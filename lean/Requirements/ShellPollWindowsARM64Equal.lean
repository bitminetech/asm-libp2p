import Models.ShellPollWindowsARM64Contract
namespace Libp2p.ShellPollWindows.ARM64
open Arm64

def Output (s v t : State) (rc : BitVec 32) :=
  t.readReg64 .x0 = 0 ∧ t.mem.read64 (output s) = (reference (initial s) rc).ready ∧
  Answer (initial s) rc (v.mem.read64) ∧
  ∀ x, records (initial s) x → t.mem.cells x = v.mem.cells x

def Footprint (s t : State) :=
  ∀ x, ¬owned s x → t.mem.cells x = s.mem.cells x

def Bound (b : Word) (s y t : State) (rc : BitVec 32) :=
  (before b s).length + 1 + (if rc.getLsbD 31 then (fallback b s).length + 1 else 0)
      + (after b s (rc.getLsbD 31)).length ≤ 18 ∧
  ∀ z, Segment b y (after b s (rc.getLsbD 31)) z → z = t

abbrev Post := Word → State → State → State → State → BitVec 32 → Prop

def Done (post : Post) (b : Word) (s v y : State) (rc : BitVec 32) :=
  ∃ t, Segment b y (after b s (rc.getLsbD 31)) t ∧ post b s v y t rc

def Results (post : Post) : Prop :=
  ∀ b s, Boundary b s →
    ∃ u, Segment b s (before b s) u ∧ Ready b s u (initial s) ∧
      (∀ w, Segment b s (before b s) w → w = u) ∧
      ∀ v rc, Reply u v (initial s) rc →
        if rc.getLsbD 31 then
          ∃ w ms, (reference (initial s) rc).delay = some ms ∧ Segment b v (fallback b s) w ∧
            DelayReady b w ms ∧ (∀ z, Segment b v (fallback b s) z → z = w) ∧
            ∀ y, Native w y (fun _ => False) → Done post b s v y rc
        else (reference (initial s) rc).delay = none ∧ Done post b s v v rc

def ReferenceClaim := Results (fun _ s v _ t rc => Output s v t rc)
def ABIClaim := Results (fun _ s _ _ t _ => Preserved s t)
def MemoryClaim := Results (fun _ s _ _ t _ => Footprint s t)
def TerminationClaim := Results (fun b s _ y t rc => Bound b s y t rc)
def EffectsClaim := Results (fun _ s v _ t rc =>
  Preserved s t ∧ Output s v t rc ∧ Footprint s t)

def PublicTraceClaim : Prop :=
  Results (fun b s _ _ _ rc =>
    ∀ y : State, frame y = frame s → countPtr y = countPtr s → timeoutPtr y = timeoutPtr s →
      output y = output s → initial y = initial s →
      before b s = before b y ∧ fallback b s = fallback b y ∧
      reference (initial s) rc = reference (initial y) rc ∧
      after b s (rc.getLsbD 31) = after b y (rc.getLsbD 31))

def timingSafe : Instr → Bool
  | .stp .W64 _ _ _ | .ldp .W64 false _ _ _ | .str .X64 _ _
  | .addSubImm _ _ _ _ _ _ | .logicalShift .W32 .ORR _ _ _ .LSL 0
  | .moveWide _ .MOVZ _ _ _ | .tbz .W32 false _ _ _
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

end Libp2p.ShellPollWindows.ARM64
