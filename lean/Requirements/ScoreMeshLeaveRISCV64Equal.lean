import Models.ScoreMeshLeaveRISCV64Contract
import Requirements.HeapFreeRISCV64Equal

noncomputable section
namespace Libp2p.ScoreMeshLeave.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open MplexHeader.RISCV64 (physicalApart)
open VarintLength.RISCV64 (patchWord)

def Footprint (c : Call) (p : Mapping) (s t : Machine) : Prop :=
  ∀ a : Address, (∀ x, c.owned x → a ≠ p.physical x) → t.mem[a.toNat]? = s.mem[a.toNat]?



abbrev Events := List Observation
abbrev ChildEvents := List Decay.RISCV64.Observation

def Safe (c : Call) (xs : Events) := ∀ o ∈ xs, ∀ a n, o.data = some (a,n) → c.readable a n
def Traffic (c : Call) (xs : ChildEvents) := ∀ o ∈ xs, Decay.RISCV64.DataAllowed c.child o

inductive Run (c : Call) (p : Mapping) (s : Machine) : Events → ChildEvents → Events → Machine → Prop
  | direct {xs t} (steps : Segment c.base c.caller s xs t) (back : t.regs.get? .PC = some c.caller) :
      Run c p s xs [] [] t
  | square {xs ys t u v} (first : Segment c.base c.caller s xs t)
      (enter : t.regs.get? .PC = some c.child.base)
      (call : Decay.RISCV64.Run c.child p t u)
      (last : Segment c.base c.caller u ys v) (back : v.regs.get? .PC = some c.caller) :
      Run c p s xs (Decay.RISCV64.callTrace c.child p t) ys v

def addFlags (f : BehaviourPenalty.Exceptions) : BitVec 5 :=
  if f.invalid then 16 else if f.overflow then 5 else if f.inexact then 1 else 0

def afterCompare (q : Request) (f : Controls) :=
  if BehaviourPenalty.isNaN q.deliveries || BehaviourPenalty.isNaN q.threshold then raised f 16 else f

def penaltyFlags (q : Request) (f : Controls) :=
  let d := Binary64.rvSub q.threshold q.deliveries
  let square := Decay.canonical d.1 d.1 0
  let sum := Binary64.rvAdd square.1 q.failure
  raised (raised (raised f (addFlags d.2)) (Decay.RISCV64.raisedFlags square.2)) (addFlags sum.2)

def finalFlags (c : Call) (s : Machine) :=
  if charge .riscv64 c.q then penaltyFlags c.q (controls s)
  else if eligible c.q then afterCompare c.q (controls s) else controls s

def ABI (c : Call) (p : Mapping) (s t : Machine) :=
  Stable p s t ∧ t.regs.get? .PC = some c.caller ∧
  t.regs.get? .x2 = some c.stack ∧ t.regs.get? .x1 = some c.caller

def Value (c : Call) (p : Mapping) (s t : Machine) :=
  (∀ a : Address, (∀ x, c.localMem.Contains x → a ≠ p.physical x) →
    t.mem[a.toNat]? = (result c p s).mem[a.toNat]?) ∧
  t.regs.get? .x10 = some 0 ∧ controls t = finalFlags c s

def Results (post : Call → Mapping → Machine → Events → ChildEvents → Events → Machine → Prop) : Prop :=
  ∀ c p s, Boundary c p s → ∃ xs ys zs t, Run c p s xs ys zs t ∧ post c p s xs ys zs t

def ReferenceClaim : Prop := Results (fun c p s _ _ _ t => Value c p s t ∧
    t.regs.get? .x10 = some (reference .riscv64 c.q).1)
def ABIClaim : Prop := Results (fun c p s _ _ _ t => ABI c p s t)
def MemoryClaim : Prop := Results (fun c p s xs ys zs t => Footprint c p s t ∧
  Safe c xs ∧ Traffic c ys ∧ Safe c zs)
def TerminationClaim : Prop :=
  Results (fun c p s xs ys zs t => xs.length + ys.length + zs.length ≤ 990 ∧
    t.regs.get? .PC = some c.caller ∧ ∀ l r m u, Run c p s l r m u → l = xs ∧ r = ys ∧ m = zs ∧ u = t)
def DisclosureClaim : Prop := Results (fun c p s _ _ _ t => Value c p s t ∧ Footprint c p s t)
def EffectsClaim : Prop := Results (fun c p s _ _ _ t => ABI c p s t ∧ Value c p s t)
def PublicTraceClaim : Prop := ∀ c p q s t, Boundary c p s → Boundary c q t →
  ∃ xs ys zs u v, Run c p s xs ys zs u ∧ Run c q t xs ys zs v ∧
    ∀ l r m k j n a b, Run c p s l r m a → Run c q t k j n b →
      l = k ∧ r = j ∧ m = n ∧ a.regs.get? .x10 = b.regs.get? .x10

def timingSafe (i : instruction) : Bool :=
  match i with
  | .JAL _ | .JALR _ | .RTYPE _ | .ITYPE _ | .SHIFTIOP _ | .BTYPE _
  | .LOAD (_,_,_,false,8) | .STORE (_,_,_,8) | .CSRReg (1,.Regidx 12,.Regidx 0,.CSRRS) => true
  | _ => false

def requirements : Discv5.Baseline.Requirements where
  image := image.map UInt8.ofBitVec
  reference := ReferenceClaim
  abi := ABIClaim
  memorySafety := MemoryClaim
  termination := TerminationClaim
  concurrency := MemoryClaim ∧ EffectsClaim
  publicTrace := PublicTraceClaim
  disclosure := DisclosureClaim
  timing := sites.all (fun s => timingSafe s.scalar) = true ∧
    Decay.RISCV64.TimingClaim ∧ PublicTraceClaim
  effects := EffectsClaim

end Libp2p.ScoreMeshLeave.RISCV64
