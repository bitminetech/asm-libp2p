import Requirements.ShellLayoutARM64Equal
import Requirements.ShellWsaStartARM64Equal
import Models.ShellInitARM64WindowsPlatform
namespace Libp2p.ShellInit.ARM64.Windows
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)


def Footprint (s t : State) :=
  ∀ p, ¬owned s p → t.mem.cells p = s.mem.cells p

/-- The specification allows any private stack bytes. All bytes outside the
    stack are accounted for, including unused storage and the size header. -/
def Output (s t : State) (refs more : Nat) (rc : Option (BitVec 32)) : Prop :=
  let out := result (params s) (size s) refs rc
  t.readReg64 .x0 = out.status ∧ more = out.references ∧
    if action (params s) (size s) = .initialize then
      ∃ m : Memory, (∀ p, ¬body s p → m.cells p = s.mem.cells p) ∧
        t.mem.read64 (context s+72) = out.started ∧
        ∀ p, ¬stack s p → ¬Contains (context s+72) 8 p →
          t.mem.cells p = (initialMemory Memory.write64 (params s) m (context s)).cells p
    else ∀ p, ¬body s p → t.mem.cells p = s.mem.cells p

def layoutTrace (b : Word) (s : State) :=
  (ShellLayout.ARM64.path (params s)).map
    (ShellLayout.ARM64.eventAt (layoutBase b) (input s) (layout s))

def cost (b : Word) (s : State) (mid : List Observation) (nativeSteps : Nat) :=
  (enterTrace b s).length + (layoutTrace b s).length +
    mid.length + nativeSteps + (leaveTrace b s).length

abbrev Post := Word → State → State → Nat → Nat → Option (BitVec 32) → Nat → Prop

def Finish (post : Post) (b : Word) (s x : State)
    (refs more : Nat) (rc : Option (BitVec 32)) (steps : Nat) :=
  ∃ t, Single b x (leaveTrace b s) t ∧ post b s t refs more rc steps

def Startup (post : Post) (b : Word) (s x : State) (refs : Nat) :=
  ShellWsaStart.ARM64.Boundary (startBase b) x ∧
  x.sp = frame s ∧ x.readReg64 .x0 = context s ∧
  ∃ u, ShellWsaStart.ARM64.Segment (startBase b) x (ShellWsaStart.ARM64.before (startBase b) x) u ∧
    ShellWsaStart.ARM64.Ready (startBase b) u (ShellWsaStart.request (ShellWsaStart.ARM64.data x)) ∧
    (∀ z, ShellWsaStart.ARM64.Segment (startBase b) x (ShellWsaStart.ARM64.before (startBase b) x) z → z = u) ∧
    ∀ v rc more, ShellWsaStart.ARM64.Reply u v rc refs more →
      ∃ y, ShellWsaStart.ARM64.Segment (startBase b) v (ShellWsaStart.ARM64.after (startBase b) x rc) y ∧
        ShellWsaStart.ARM64.Bound (startBase b) x v y rc ∧
        Finish post b s y refs more (some rc) (cost b s (fillTrace b s)
          ((ShellWsaStart.ARM64.before (startBase b) x).length + 1 + (ShellWsaStart.ARM64.after (startBase b) x rc).length))

def Continue (post : Post) (b : Word) (s v : State) (refs : Nat) : Prop :=
  match action (params s) (size s) with
  | .invalid => ∃ x, Single b v (rejectTrace b s) x ∧
      Finish post b s x refs refs none (cost b s (rejectTrace b s) 0)
  | .short => ∃ x, Single b v (smallTrace b s) x ∧
      Finish post b s x refs refs none (cost b s (smallTrace b s) 0)
  | .initialize => ∃ x, Single b v (fillTrace b s) x ∧
      Startup post b s x refs

def Results (post : Post) : Prop :=
  ∀ b s refs, Boundary b s → Platform b s →
    ∃ u v, Single b s (enterTrace b s) u ∧
      ShellLayout.ARM64.Entry (layoutBase b) u ∧
      ShellLayout.ARM64.Run (layoutBase b) u v ∧
      (∀ y, ShellLayout.ARM64.Run (layoutBase b) u y → y = v) ∧
      ShellLayout.ARM64.callTrace (layoutBase b) u = layoutTrace b s ∧
      Continue post b s v refs

/-- The layout words, size, addresses and OS result are public. Initial
    contents of the context beyond its header cannot select an access. -/
def Public (b : Word) (s : State) :=
  ∀ y : State, y.sp = s.sp → input y = input s → context y = context s →
    params y = params s → size y = size s →
    action (params y) (size y) = action (params s) (size s) ∧
    enterTrace b y = enterTrace b s ∧ layoutTrace b y = layoutTrace b s ∧
    rejectTrace b y = rejectTrace b s ∧ smallTrace b y = smallTrace b s ∧
    fillTrace b y = fillTrace b s ∧ leaveTrace b y = leaveTrace b s

def ReferenceClaim := Results (fun _ s t refs more rc _ => Output s t refs more rc)
def ABIClaim := Results (fun _ s t _ _ _ _ => Preserved s t)
def MemoryClaim := Results (fun _ s t _ _ _ _ => Footprint s t)
def TerminationClaim := Results (fun _ _ _ _ _ _ n => n ≤ 393420)
def EffectsClaim := Results (fun _ s t refs more rc _ => Preserved s t ∧ Footprint s t ∧ Output s t refs more rc)
def PublicTraceClaim := Results (fun b s _ _ _ _ _ => Public b s)

def Callees := Discv5.Baseline.Equal ShellLayout.ARM64.requirements ∧ Discv5.Baseline.Equal ShellWsaStart.ARM64.requirements

def timingSafe : Instr → Bool
  | .stp .W64 _ _ _ | .ldp .W64 false _ _ _ | .str .X64 _ _
  | .addSubImm .W64 _ _ _ _ _ | .logicalShift _ .ORR _ _ _ .LSL 0
  | .addSubShift .W64 _ _ _ _ .LSL 0 | .cbz .W64 _ _ _
  | .moveWide .W64 _ _ _ _ | .ldr .W64 .X64 false _ _
  | .bCond .CC _ | .bl _ | .ret .lr => true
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
  effects := EffectsClaim ∧ Callees

end Libp2p.ShellInit.ARM64.Windows
