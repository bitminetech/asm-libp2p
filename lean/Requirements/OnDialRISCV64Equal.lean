import Models.OnDialRISCV64Contract

noncomputable section
namespace Libp2p.OnDial.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open MplexHeader.RISCV64 (physicalApart)
open VarintLength.RISCV64 (patchWord)

def Footprint (c : Call) (p : Mapping) (s t : Machine) : Prop :=
  ∀ a : Address, (∀ x, c.owned x → a ≠ p.physical x) → t.mem[a.toNat]? = s.mem[a.toNat]?

def Permitted (c : Call) (os : List Observation) :=
  ∀ o ∈ os, ∀ a n, o.data = some (a,n) →
    c.allowed a n ∨ (n = 1 ∧ offset c.q ≠ 0 ∧ ∃ i, i < c.q.idLen ∧
      (a = c.request+word i+64 ∨ a = c.row+word i+80))
def Safe (c : Call) : Prop :=
  Permitted c (startPath c) ∧ Permitted c (postPath c) ∧ Permitted c (exitPath c) ∧
    ConnNew.RISCV64.Safe c.alloc ∧ (drop c.q → ConnFree.RISCV64.Safe c.free)

def timingSafe (i : instruction) : Bool :=
  match i with
  | .LOAD (_,_,_,true,1) | .STORE (_,_,_,1) | .SHIFTIOP (10,_,_,.SLLI)
  | .SHIFTIOP (13,_,_,.SLLI) | .SHIFTIOP (27,_,_,.SLLI)
  | .MUL (_,_,_,⟨.Low,.Signed,.Signed⟩) | .BTYPE (_,_,_,.BLTU) | .RTYPE (_,_,_,.SUB) => true
  | _ => ConnNew.RISCV64.timingSafe i

def releaseTrace (c : Call) :=
  if drop c.q then ConnFree.RISCV64.events c.free else []

def cost (c : Call) :=
  (startPath c).length + ConnNew.RISCV64.cost c.alloc + (postPath c).length +
    (releaseTrace c).length + (exitPath c).length

def Matches (c : Call) (p : Mapping) (s t : Machine) := t.mem = (result c p s).mem

def PublicTraceClaim : Prop := ∀ c d p s t, Boundary c p s → Boundary d p t →
  c.base = d.base → c.state = d.state → c.request = d.request → c.actions = d.actions →
  c.clock = d.clock → c.stack = d.stack → c.q.count = d.q.count → c.q.size = d.q.size →
  c.q.transport = d.q.transport → c.q.idLen = d.q.idLen →
  AllocSlot.SameLayout c.q.allocation.table d.q.allocation.table →
  ConnNew.slot c.q.allocation = ConnNew.slot d.q.allocation →
  c.q.allocation.heap = d.q.allocation.heap → (drop c.q → c.q.release = d.q.release) →
  ∃ a b, Run c p s a ∧ Run d p t b ∧ startPath c = startPath d ∧
    ConnNew.RISCV64.stages c.alloc = ConnNew.RISCV64.stages d.alloc ∧
    ConnNew.RISCV64.lookupTrace c.alloc = ConnNew.RISCV64.lookupTrace d.alloc ∧
    HeapAlloc.RISCV64.events c.alloc.alloc = HeapAlloc.RISCV64.events d.alloc.alloc ∧
    postPath c = postPath d ∧ releaseTrace c = releaseTrace d ∧ exitPath c = exitPath d

def Results (post : Call → Mapping → Machine → Machine → Prop) : Prop :=
  ∀ c p s, Boundary c p s →
    ∃ t, Run c p s t ∧ post c p s t

def ReferenceClaim : Prop :=
  Results (fun c p s t => t.regs.get? .x10 = some 0#64 ∧ Matches c p s t)
def ABIClaim : Prop :=
  Results (fun c p s t => Stable p s t ∧ t.regs.get? .PC = some c.caller ∧ t.regs.get? .x2 = some c.stack ∧ t.regs.get? .x1 = some c.caller)
def MemoryClaim : Prop :=
  Results (fun c p s t => Footprint c p s t ∧ Safe c ∧ Discv5.Baseline.Equal ConnNew.RISCV64.requirements ∧
    Discv5.Baseline.Equal ConnFree.RISCV64.requirements)
def TerminationClaim : Prop :=
  Results (fun c p s t => cost c ≤ 4980 + 7*c.q.idLen + 11*c.q.allocation.table.heads.length ∧ ∀ u, Run c p s u → u = t)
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
    ConnNew.RISCV64.requirements.timing ∧ ConnFree.RISCV64.requirements.timing ∧ PublicTraceClaim
  effects := EffectsClaim

end Libp2p.OnDial.RISCV64
