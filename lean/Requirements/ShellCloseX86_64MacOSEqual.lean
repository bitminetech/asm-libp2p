import Models.ShellCloseX86_64MacOSWalk
namespace Libp2p.ShellClose.X86_64.MacOS
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)


def Footprint (s t : Cpu) :=
  ∀ p, ¬owned s p → t.mem.read p = s.mem.read p

def Outcome (s t : Cpu) (refs more : Nat) (rc : Option (BitVec 32)) :=
  let out := cleanup (started s) refs rc
  t.regs.rax = 0 ∧ more = out.references ∧ t.mem.readSize .q (context s+72) = out.started ∧
    ∀ p, ¬stack s p → ¬Region (context s+72) 8 p →
      t.mem.read p = (closed (fun m => Mem.writeSize m .q) s.mem (context s) (stride s) (entries s) (capacity s)).read p

def Order (b : Word) (s : Cpu) :=
  calls (fixedPlan b s ++ dynamicPlan b s) = released (descriptors s) ∧
    (calls (fixedPlan b s ++ dynamicPlan b s)).Nodup

def Public (b : Word) (s : Cpu) :=
  ∀ y : Cpu, y.regs.rsp = s.regs.rsp → context y = context s → stride y = stride s →
    entries y = entries s → fixedSlots y = fixedSlots s → dynamicSlots y = dynamicSlots s →
    started y = started s →
    enterTrace b y = enterTrace b s ∧ switchTrace b y = switchTrace b s ∧
    fixedPlan b y = fixedPlan b s ∧ dynamicPlan b y = dynamicPlan b s ∧
    sendTrace b y = sendTrace b s ∧ reloadTrace b y = reloadTrace b s ∧
    doneTrace b y = doneTrace b s ∧ leaveTrace b y = leaveTrace b s

def steps (b : Word) (s : Cpu) (native : Nat) :=
  (enterTrace b s).length + cost b s (fixedPlan b s) + (switchTrace b s).length +
    cost b s (dynamicPlan b s) + (doneTrace b s).length + native + (leaveTrace b s).length

abbrev Post := Word → Cpu → Cpu → Nat → Nat → Option (BitVec 32) → Nat → Prop

def Finish (post : Post) (r : Rights) (b : Word) (s x : Cpu)
    (refs more : Nat) (rc : Option (BitVec 32)) (native : Nat) :=
  ∃ t, Single r b x (leaveTrace b s) t ∧ post b s t refs more rc (steps b s native)

def Results (post : Post) : Prop :=
  ∀ r b s refs, Boundary r b s →
    ∃ v, Single r b s (enterTrace b s) v ∧
      Walk r b s (fun x =>
        ∃ y, Single r b x (switchTrace b s) y ∧
          Walk r b s (fun z =>
            ∃ u, Single r b z (doneTrace b s) u ∧
              Finish post r b s u refs refs none 0) (dynamicPlan b s) y) (fixedPlan b s) v

def ReferenceClaim := Results (fun _ s t refs more rc _ => Outcome s t refs more rc)
def ABIClaim := Results (fun _ s t _ _ _ _ => Preserved s t)
def MemoryClaim := Results (fun _ s t _ _ _ _ => Footprint s t)
def TerminationClaim := Results (fun _ _ _ _ _ _ n => n ≤ 1705000)
def EffectsClaim := Results (fun b s t refs more rc _ =>
  Preserved s t ∧ Footprint s t ∧ Order b s ∧ Outcome s t refs more rc)
def PublicTraceClaim := Results (fun b s _ _ _ _ _ => Public b s)

def timingSafe (i : Instr) : Bool :=
  match i.op with
  | .bin .add _ _ _ | .bin .sub _ _ _ | .bin .test _ _ _ | .bin .xor _ _ _
  | .bin .cmp _ _ _ | .mov _ _ _ | .lea _ _ _ | .call (.rel _)
  | .jcc .ne _ | .jcc .e _ | .jmp (.rel _) | .ret => true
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
  effects := EffectsClaim

end Libp2p.ShellClose.X86_64.MacOS
