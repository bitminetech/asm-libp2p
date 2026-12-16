import Models.ScoreRejectedRISCV64Contract
import Requirements.HeapFreeRISCV64Equal

noncomputable section
namespace Libp2p.ScoreRejected.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open MplexHeader.RISCV64 (physicalApart)
open VarintLength.RISCV64 (patchWord)

def Footprint (c : Call) (p : Mapping) (s t : Machine) : Prop :=
  ∀ a : Address, (∀ x, c.owned x → a ≠ p.physical x) → t.mem[a.toNat]? = s.mem[a.toNat]?

def Safe (c : Call) : Prop :=
  ∀ o ∈ events c, ∀ a n, o.data = some (a,n) → c.allowed a n


def timingSafe (i : instruction) : Bool :=
  match i with
  | .LOAD (_,_,_,true,2) | .JAL (_, .Regidx 1) => true
  | _ => ScoreInvalid.RISCV64.timingSafe i

def Traffic (c : Call) : List Delivery → List Trace → Prop
  | [], [] => True
  | x::xs, path::paths =>
    (BehaviourPenalty.RISCV64.byteTraffic path = if ScoreInvalid.active (c.inner x).q then
      BehaviourPenalty.RISCV64.bufferTraffic (c.inner x).add else []) ∧ Traffic c xs paths
  | _, _ => False

def PublicTraceClaim : Prop := ∀ c p q s t, Boundary c p s → Boundary c q t →
  ∃ paths a b, Run c p s paths a ∧ Run c q t paths b ∧
    ∀ es fs u v, Run c p s es u → Run c q t fs v → es = fs ∧ u.regs.get? .x10 = v.regs.get? .x10

def Results (post : Call → Mapping → Machine → List Trace → Machine → Prop) : Prop :=
  ∀ c p s, Boundary c p s →
    ∃ paths t, Run c p s paths t ∧ post c p s paths t

def Value (c : Call) (p : Mapping) (s t : Machine) :=
  t.regs.get? .x10 = some 0 ∧ t.mem = (result c p s).mem ∧
    controls t = flags raised c.q.cfg c.q.rows (controls s)
def ABI (c : Call) (p : Mapping) (s t : Machine) :=
  Stable p s t ∧ t.regs.get? .PC = some c.caller ∧ t.regs.get? .x2 = s.regs.get? .x2 ∧
    t.regs.get? .x1 = some c.caller
def ReferenceClaim : Prop := Results (fun c p s _ t => Value c p s t)
def ABIClaim : Prop := Results (fun c p s _ t => ABI c p s t)
def MemoryClaim : Prop :=
  Results (fun c p s paths t => Footprint c p s t ∧ Safe c ∧ Traffic c c.q.rows paths)
def TerminationClaim : Prop :=
  Results (fun c p s paths t => (events c).length + paths.flatten.length ≤ 14 + 654*c.q.rows.length ∧
    ∀ es u, Run c p s es u → es = paths ∧ u = t)
def DisclosureClaim : Prop :=
  Results (fun c p s _ t => Value c p s t ∧ Footprint c p s t)
def EffectsClaim : Prop :=
  Results (fun c p s _ t => ABI c p s t ∧ Value c p s t)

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
    ScoreInvalid.RISCV64.requirements.timing ∧ PublicTraceClaim
  effects := EffectsClaim

end Libp2p.ScoreRejected.RISCV64
