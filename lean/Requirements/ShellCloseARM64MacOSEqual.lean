import Models.ShellCloseARM64MacOSWalk
namespace Libp2p.ShellClose.ARM64.MacOS
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)


def Footprint (s t : State) :=
  ∀ p, ¬owned s p → t.mem.cells p = s.mem.cells p

def Outcome (s t : State) (refs more : Nat) (rc : Option (BitVec 32)) :=
  let out := cleanup (started s) refs rc
  t.readReg64 .x0 = 0 ∧ more = out.references ∧ t.mem.read64 (context s+72) = out.started ∧
    ∀ p, ¬stack s p → ¬Contains (context s+72) 8 p →
      t.mem.cells p = (closed Memory.write64 s.mem (context s) (stride s) (entries s) (capacity s)).cells p

def Order (b : Word) (s : State) :=
  calls (fixedPlan b s ++ dynamicPlan b s) = released (descriptors s) ∧
    (calls (fixedPlan b s ++ dynamicPlan b s)).Nodup

def Public (b : Word) (s : State) :=
  ∀ y : State, y.sp = s.sp → context y = context s → stride y = stride s →
    entries y = entries s → fixedSlots y = fixedSlots s → dynamicSlots y = dynamicSlots s →
    started y = started s →
    enterTrace b y = enterTrace b s ∧ switchTrace b y = switchTrace b s ∧
    fixedPlan b y = fixedPlan b s ∧ dynamicPlan b y = dynamicPlan b s ∧
    sendTrace b y = sendTrace b s ∧ reloadTrace b y = reloadTrace b s ∧
    doneTrace b y = doneTrace b s ∧ leaveTrace b y = leaveTrace b s

def steps (b : Word) (s : State) (native : Nat) :=
  (enterTrace b s).length + cost b s (fixedPlan b s) + (switchTrace b s).length +
    cost b s (dynamicPlan b s) + (doneTrace b s).length + native + (leaveTrace b s).length

abbrev Post := Word → State → State → Nat → Nat → Option (BitVec 32) → Nat → Prop

def Finish (post : Post) (b : Word) (s x : State)
    (refs more : Nat) (rc : Option (BitVec 32)) (native : Nat) :=
  ∃ t, Single b x (leaveTrace b s) t ∧ post b s t refs more rc (steps b s native)

def Results (post : Post) : Prop :=
  ∀ b s refs, Boundary b s →
    ∃ v, Single b s (enterTrace b s) v ∧
      Walk b s (fun x =>
        ∃ y, Single b x (switchTrace b s) y ∧
          Walk b s (fun z =>
            ∃ u, Single b z (doneTrace b s) u ∧
              Finish post b s u refs refs none 0) (dynamicPlan b s) y) (fixedPlan b s) v

def ReferenceClaim := Results (fun _ s t refs more rc _ => Outcome s t refs more rc)
def ABIClaim := Results (fun _ s t _ _ _ _ => Preserved s t)
def MemoryClaim := Results (fun _ s t _ _ _ _ => Footprint s t)
def TerminationClaim := Results (fun _ _ _ _ _ _ n => n ≤ 1705000)
def EffectsClaim := Results (fun b s t refs more rc _ =>
  Preserved s t ∧ Footprint s t ∧ Order b s ∧ Outcome s t refs more rc)
def PublicTraceClaim := Results (fun b s _ _ _ _ _ => Public b s)

def timingSafe : Instr → Bool
  | .stp .W64 _ _ _ | .ldp .W64 false _ _ _ | .str .X64 _ _
  | .addSubImm .W64 _ _ _ _ _ | .logicalShift _ .ORR _ _ _ .LSL 0
  | .addSubShift .W64 _ _ _ _ .LSL 0 | .cbz .W64 _ _ _
  | .moveWide .W64 _ _ _ _ | .ldr .W64 .X64 false _ _
  | .b _ | .system false 0 | .bl _ | .ret .lr => true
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

end Libp2p.ShellClose.ARM64.MacOS
