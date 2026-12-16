import Models.StreamNewRISCV64Contract

noncomputable section
namespace Libp2p.StreamNew.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord)

def Footprint (c : Call) (p : Mapping) (s t : Machine) : Prop :=
  ∀ a : Address, (∀ x, c.owned x → a ≠ p.physical x) → t.mem[a.toNat]? = s.mem[a.toNat]?

def Permitted (c : Call) (os : List Observation) :=
  ∀ o ∈ os, ∀ a n, o.data = some (a,n) → c.allowed a n
def Safe (c : Call) : Prop :=
  Permitted c (initial c) ∧ Permitted c (test c) ∧ Permitted c (epilogue c) ∧
  (slot c.q ≠ 0 → Permitted c (publishPath c) ∧ (c.q.head ≠ -1 → Permitted c (backPath c)))

def timingSafe (i : instruction) : Bool :=
  match i with
  | .SHIFTIOP (_,_,_,.SRLI) | .SHIFTIOP (_,_,_,.SLLI)
  | .RTYPE (_,_,_,.AND) | .RTYPE (_,_,_,.SUB) | .MUL _ | .UTYPE (_,_,.LUI) | .JAL (_, .Regidx 1) => true
  | _ => AllocSlot.RISCV64.timingSafe i

def lookupTrace (c : Call) :=
  AllocSlot.RISCV64.publicTrace (c.base-26592) (c.frame+40) c.state c.actions c.q.table

open scoped Classical in
def stages (c : Call) :=
  initial c ++ test c ++
    (if slot c.q = 0 then [] else publishPath c) ++
    (if slot c.q = 0 ∨ c.q.head = -1 then [] else backPath c) ++ epilogue c

def cost (c : Call) := (stages c).length + (lookupTrace c).length

def Matches (c : Call) (p : Mapping) (s t : Machine) := t.mem = (result c p s).mem

def PublicTraceClaim : Prop := ∀ c d p s t, Boundary c p s → Boundary d p t →
  c.base = d.base → c.state = d.state → c.request = d.request → c.actions = d.actions →
  c.stack = d.stack → AllocSlot.SameLayout c.q.table d.q.table →
  slot c.q = slot d.q → conn c.q = conn d.q → c.q.head = d.q.head →
  ∃ a b, Run c p s a ∧ Run d p t b ∧ stages c = stages d ∧ lookupTrace c = lookupTrace d

def Results (post : Call → Mapping → Machine → Machine → Prop) : Prop :=
  ∀ c p s, Boundary c p s →
    ∃ t, Run c p s t ∧ post c p s t

def ReferenceClaim : Prop :=
  Results (fun c p s t => t.regs.get? .x10 = some 0#64 ∧ Outcome c.q ∧ Matches c p s t)
def ABIClaim : Prop :=
  Results (fun c p s t => Stable p s t ∧ t.regs.get? .PC = some c.caller ∧ t.regs.get? .x2 = some c.stack ∧ t.regs.get? .x1 = some c.caller)
def MemoryClaim : Prop :=
  Results (fun c p s t => Footprint c p s t ∧ Safe c ∧ Discv5.Baseline.Equal AllocSlot.RISCV64.requirements)
def TerminationClaim : Prop :=
  Results (fun c p s t => cost c ≤ 1350 + 11*c.q.table.heads.length ∧ ∀ u, Run c p s u → u = t)
def DisclosureClaim : Prop :=
  Results (fun c p s t => t.regs.get? .x10 = some 0#64 ∧ Matches c p s t)
def EffectsClaim : Prop :=
  Results (fun c p s t => Stable p s t ∧ t.regs.get? .PC = some c.caller ∧ t.regs.get? .x2 = some c.stack ∧ t.regs.get? .x1 = some c.caller ∧ Matches c p s t)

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
    AllocSlot.RISCV64.requirements.timing ∧ PublicTraceClaim
  effects := EffectsClaim

end Libp2p.StreamNew.RISCV64
