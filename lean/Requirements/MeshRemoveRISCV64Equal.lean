import Models.MeshRemoveRISCV64Contract
import Requirements.HeapFreeRISCV64Equal

noncomputable section
namespace Libp2p.MeshRemove.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open MplexHeader.RISCV64 (physicalApart)
open VarintLength.RISCV64 (patchWord)

def Footprint (c : Call) (p : Mapping) (s t : Machine) : Prop :=
  ∀ a : Address, (∀ x, c.owned x → a ≠ p.physical x) → t.mem[a.toNat]? = s.mem[a.toNat]?



abbrev Events := List Observation
abbrev ChildEvents := ScoreMeshLeave.RISCV64.ChildEvents

def lead (c : Call) := [event c.base 0,event c.base 1 (some (c.frame+24,8)),
  event c.base 2 (some (c.frame,8)),event c.base 3 (some (c.frame+8,8)),event c.base 4]

def tailTrace (c : Call) :=
  [event c.base 5 (some (c.frame,8)), event c.base 6 (some (c.frame+8,8)),
   event c.base 7 (some (c.cell,8)),event c.base 8,event c.base 9 (some (c.cell,8)),
   event c.base 10 (some (c.topic+288,8)),event c.base 11,event c.base 12 (some (c.topic+288,8)),
   event c.base 13 (some (c.frame+24,8)),event c.base 14,event c.base 15]

def Safe (c : Call) (xs : Events) := ∀ o ∈ xs, ∀ a n, o.data = some (a,n) → c.readable a n
def Run (c : Call) (p : Mapping) (s : Machine) (xs : Events) (ys : ChildEvents)
    (zs : Events) (u : Machine) : Prop :=
  ∃ t v, Segment c.base c.caller s (lead c) t ∧
    t.regs.get? .PC = some c.child.base ∧
    ScoreMeshLeave.RISCV64.Run c.child p t xs ys zs v ∧
    v.regs.get? .PC = some (c.base+20) ∧ Segment c.base c.caller v (tailTrace c) u

def ABI (c : Call) (p : Mapping) (s t : Machine) :=
  Stable p s t ∧ t.regs.get? .PC = some c.caller ∧
  t.regs.get? .x2 = some c.stack ∧ t.regs.get? .x1 = some c.caller

def Value (c : Call) (p : Mapping) (s t : Machine) :=
  (∀ a : Address, (∀ x, c.stackBytes x → a ≠ p.physical x) →
    t.mem[a.toNat]? = (result c p s).mem[a.toNat]?) ∧
  t.regs.get? .x10 = some 0 ∧ controls t = ScoreMeshLeave.RISCV64.finalFlags c.child s

def Results (post : Call → Mapping → Machine → Events → ChildEvents → Events → Machine → Prop) : Prop :=
  ∀ c p s, Boundary c p s → ∃ xs ys zs t, Run c p s xs ys zs t ∧ post c p s xs ys zs t

def ReferenceClaim : Prop := Results (fun c p s _ _ _ t => Value c p s t ∧
    t.regs.get? .x10 = some (reference .riscv64 c.q).1)
def ABIClaim : Prop := Results (fun c p s _ _ _ t => ABI c p s t)
def MemoryClaim : Prop := Results (fun c p s xs ys zs t => Footprint c p s t ∧
  Safe c (lead c) ∧ Safe c (tailTrace c) ∧
  ScoreMeshLeave.RISCV64.Safe c.child xs ∧ ScoreMeshLeave.RISCV64.Traffic c.child ys ∧
  ScoreMeshLeave.RISCV64.Safe c.child zs)
def TerminationClaim : Prop :=
  Results (fun c p s xs ys zs t => (lead c).length + xs.length + ys.length + zs.length + (tailTrace c).length ≤ 1006 ∧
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
    ScoreMeshLeave.RISCV64.requirements.timing ∧ PublicTraceClaim
  effects := EffectsClaim

end Libp2p.MeshRemove.RISCV64
