import Requirements.ShellLayoutX86_64Equal
import Requirements.ShellWsaStartX86_64Equal
import Models.ShellInitX86_64WindowsPlatform
namespace Libp2p.ShellInit.X86_64.Windows
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)


def Footprint (s t : Cpu) :=
  ∀ p, ¬owned s p → t.mem.read p = s.mem.read p

/-- The specification allows any private stack bytes. All bytes outside the
    stack are accounted for, including unused storage and the size header. -/
def Output (s t : Cpu) (refs more : Nat) (rc : Option (BitVec 32)) : Prop :=
  let out := result (params s) (size s) refs rc
  t.regs.rax = out.status ∧ more = out.references ∧
    if action (params s) (size s) = .initialize then
      ∃ m : Mem, (∀ p, ¬body s p → m.read p = s.mem.read p) ∧
        t.mem.readSize .q (context s+72) = out.started ∧
        ∀ p, ¬stack s p → ¬Region (context s+72) 8 p →
          t.mem.read p = (initialMemory (fun m => Mem.writeSize m .q) (params s) m (context s)).read p
    else ∀ p, ¬body s p → t.mem.read p = s.mem.read p

def layoutTrace (b : Word) (s : Cpu) :=
  (ShellLayout.X86_64.path (params s)).map
    (ShellLayout.X86_64.eventAt (layoutBase b) (input s) (layout s) (link s))

def cost (b : Word) (s : Cpu) (mid : List Observation) (nativeSteps : Nat) :=
  (enterTrace b s).length + (layoutTrace b s).length +
    mid.length + nativeSteps + (leaveTrace b s).length

abbrev Post := Word → Cpu → Cpu → Nat → Nat → Option (BitVec 32) → Nat → Prop

def Finish (post : Post) (r : Rights) (b : Word) (s x : Cpu)
    (refs more : Nat) (rc : Option (BitVec 32)) (steps : Nat) :=
  ∃ t, Single r b x (leaveTrace b s) t ∧ post b s t refs more rc steps

def Startup (post : Post) (r : Rights) (b : Word) (s x : Cpu) (refs : Nat) :=
  ShellWsaStart.X86_64.Boundary r (startBase b) x ∧
  x.regs.rsp = link s ∧ x.regs.rdi = context s ∧
  ∃ u, ShellWsaStart.X86_64.Segment r (startBase b) x (ShellWsaStart.X86_64.before (startBase b) x) u ∧
    ShellWsaStart.X86_64.Ready r (startBase b) u (ShellWsaStart.request (ShellWsaStart.X86_64.data x)) ∧
    (∀ z, ShellWsaStart.X86_64.Segment r (startBase b) x (ShellWsaStart.X86_64.before (startBase b) x) z → z = u) ∧
    ∀ v rc more, ShellWsaStart.X86_64.Reply u v rc refs more →
      ∃ y, ShellWsaStart.X86_64.Segment r (startBase b) v (ShellWsaStart.X86_64.after (startBase b) x rc) y ∧
        ShellWsaStart.X86_64.Bound r (startBase b) x v y rc ∧
        Finish post r b s y refs more (some rc) (cost b s (fillTrace b s)
          ((ShellWsaStart.X86_64.before (startBase b) x).length + 1 + (ShellWsaStart.X86_64.after (startBase b) x rc).length))

def Continue (post : Post) (r : Rights) (b : Word) (s v : Cpu) (refs : Nat) : Prop :=
  match action (params s) (size s) with
  | .invalid => ∃ x, Single r b v (rejectTrace b s) x ∧
      Finish post r b s x refs refs none (cost b s (rejectTrace b s) 0)
  | .short => ∃ x, Single r b v (smallTrace b s) x ∧
      Finish post r b s x refs refs none (cost b s (smallTrace b s) 0)
  | .initialize => ∃ x, Single r b v (fillTrace b s) x ∧
      Startup post r b s x refs

def Results (post : Post) : Prop :=
  ∀ r b s refs, Boundary r b s → Platform r b s →
    ∃ u v, Single r b s (enterTrace b s) u ∧
      ShellLayout.X86_64.Entry (layoutBase b) u ∧
      ShellLayout.X86_64.Run (layoutBase b) u v ∧
      (∀ y, ShellLayout.X86_64.Run (layoutBase b) u y → y = v) ∧
      ShellLayout.X86_64.callTrace (layoutBase b) u = layoutTrace b s ∧
      Continue post r b s v refs

/-- The layout words, size, addresses and OS result are public. Initial
    contents of the context beyond its header cannot select an access. -/
def Public (b : Word) (s : Cpu) :=
  ∀ y : Cpu, y.regs.rsp = s.regs.rsp → input y = input s → context y = context s →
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

def Callees := Discv5.Baseline.Equal ShellLayout.X86_64.requirements ∧ Discv5.Baseline.Equal ShellWsaStart.X86_64.requirements

def timingSafe (i : Instr) : Bool :=
  match i.op with
  | .bin .add _ _ _ | .bin .sub _ _ _ | .bin .test _ _ _ | .bin .xor _ _ _
  | .bin .cmp _ _ _ | .mov _ _ _ | .lea _ _ _ | .call (.rel _)
  | .jcc .ne _ | .jcc .b _ | .ret => true
  | _ => false

def requirements : Discv5.Baseline.Requirements where
  image := image
  reference := ReferenceClaim
  abi := ABIClaim
  memorySafety := MemoryClaim
  termination := TerminationClaim
  concurrency := MemoryClaim ∧ EffectsClaim
  publicTrace := PublicTraceClaim
  disclosure := ReferenceClaim ∧ MemoryClaim
  timing := instructions.all timingSafe = true ∧ PublicTraceClaim
  effects := EffectsClaim ∧ Callees

end Libp2p.ShellInit.X86_64.Windows
