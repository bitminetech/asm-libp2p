import Models.SeenAddRISCV64Contract

noncomputable section
namespace Libp2p.SeenAdd.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open MplexHeader.RISCV64 (physicalApart)
open VarintLength.RISCV64 (patchWord)

def Footprint (c : Call) (p : Mapping) (s t : Machine) : Prop :=
  ∀ a : Address, (∀ x, c.owned x → a ≠ p.physical x) → t.mem[a.toNat]? = s.mem[a.toNat]?

def Permitted (c : Call) (os : List Observation) :=
  ∀ o ∈ os, ∀ a n, o.data = some (a,n) → c.allowed a n
def probeTrace (c : Call) :=
  IdxAdd.RISCV64.publicTrace (c.base-608) c.index (c.request+8) (insert c.q) c.q.cells
def dropTrace (c : Call) :=
  if full c.q then SeenDropTail.RISCV64.events c.drop else []
def dropSetup (c : Call) := if full c.q then dropPath c else []
def Safe (c : Call) : Prop :=
  Permitted c (startPath c) ∧ Permitted c (dropSetup c) ∧ Permitted c (indexPath c) ∧
    Permitted c (postPath c) ∧ (full c.q → SeenDropTail.RISCV64.Safe c.drop) ∧
    ∀ o ∈ probeTrace c, ∀ a n, o.data = some (a,n) →
      (IdxAdd.RISCV64.Borrowed c.index (c.request+8) (2*c.q.capacity) a n ∧
        (Span ⟨c.index, 2*c.q.capacity*4⟩ a n ∨ Span ⟨c.request+8,24⟩ a n)) ∨
      (a = IdxAdd.RISCV64.resultAt c.index (insert c.q) c.q.cells ∧ n = 4 ∧
        Span ⟨IdxAdd.RISCV64.resultAt c.index (insert c.q) c.q.cells,4⟩ a n)

def timingSafe (i : instruction) : Bool :=
  match i with
  | .JAL (_, .Regidx 1) => true
  | _ => SeenDropTail.RISCV64.timingSafe i

def cost (c : Call) :=
  (startPath c).length + (dropSetup c).length + (dropTrace c).length + (indexPath c).length +
    (probeTrace c).length + (postPath c).length

def Matches (c : Call) (p : Mapping) (s t : Machine) := t.mem = (result c p s).mem

def PublicTraceClaim : Prop := ∀ c d p s t, Boundary c p s → Boundary d p t →
  c.base = d.base → c.state = d.state → c.request = d.request → c.output = d.output →
  c.stack = d.stack → c.q.entries = d.q.entries → c.q.index = d.q.index →
  c.q.capacity = d.q.capacity → c.q.head = d.q.head → c.q.used = d.q.used →
  insert c.q = insert d.q → c.q.cells = d.q.cells → (full c.q → dropRequest c.q = dropRequest d.q) →
  ∃ a b, Run c p s a ∧ Run d p t b ∧ startPath c = startPath d ∧
    dropSetup c = dropSetup d ∧ dropTrace c = dropTrace d ∧ indexPath c = indexPath d ∧
    probeTrace c = probeTrace d ∧ postPath c = postPath d

def Results (post : Call → Mapping → Machine → Machine → Prop) : Prop :=
  ∀ c p s, Boundary c p s →
    ∃ t, Run c p s t ∧ post c p s t

def ReferenceClaim : Prop :=
  Results (fun c p s t => t.regs.get? .x10 = some 0#64 ∧ Matches c p s t)
def ABIClaim : Prop :=
  Results (fun c p s t => Stable p s t ∧ t.regs.get? .PC = some c.caller ∧ t.regs.get? .x2 = some c.stack ∧ t.regs.get? .x1 = some c.caller)
def MemoryClaim : Prop :=
  Results (fun c p s t => Footprint c p s t ∧ Safe c ∧ Discv5.Baseline.Equal SeenDropTail.RISCV64.requirements ∧
    Discv5.Baseline.Equal IdxAdd.RISCV64.requirements)
def TerminationClaim : Prop :=
  Results (fun c p s t => cost c ≤ 720 + 2016*c.q.capacity ∧ ∀ u, Run c p s u → u = t)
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
    SeenDropTail.RISCV64.requirements.timing ∧ IdxAdd.RISCV64.requirements.timing ∧ PublicTraceClaim
  effects := EffectsClaim

end Libp2p.SeenAdd.RISCV64
