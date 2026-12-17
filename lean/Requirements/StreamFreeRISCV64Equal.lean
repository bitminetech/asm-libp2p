import Models.StreamFreeRISCV64Contract

noncomputable section
namespace Libp2p.StreamFree.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open MplexHeader.RISCV64 (physicalApart)
open VarintLength.RISCV64 (patchWord)

def Footprint (c : Call) (p : Mapping) (s t : Machine) : Prop :=
  ∀ a : Address, (∀ x, c.owned x → a ≠ p.physical x) → t.mem[a.toNat]? = s.mem[a.toNat]?

def Permitted (c : Call) (os : List Observation) :=
  ∀ o ∈ os, ∀ a n, o.data = some (a,n) → c.allowed a n
def Safe (c : Call) : Prop :=
  Permitted c (startPath c) ∧ Permitted c (rpcPath c) ∧ Permitted c (propsPath c) ∧
    Permitted c (postPath c) ∧ StreamReset.RISCV64.Safe c.queue ∧
    HeapFree.RISCV64.Safe c.rpc ∧ HeapFree.RISCV64.Safe c.props

def timingSafe (i : instruction) : Bool :=
  match i with
  | .RTYPE (_,_,_,.SUB) | .RTYPE (_,_,_,.XOR) | .RTYPE (_,_,_,.AND) | .RTYPE (_,_,_,.OR)
  | .ITYPE (_,_,_,.SLTIU) | .ITYPE (_,_,_,.XORI) => true
  | _ => StreamReset.RISCV64.timingSafe i

def cost (c : Call) :=
  (startPath c).length + (StreamReset.RISCV64.events c.queue).length + (rpcPath c).length +
    (HeapFree.RISCV64.events c.rpc).length + (propsPath c).length +
    (HeapFree.RISCV64.events c.props).length + (postPath c).length

def Matches (c : Call) (p : Mapping) (s t : Machine) := t.mem = (result c p s).mem

def PublicTraceClaim : Prop := ∀ c d p s t, Boundary c p s → Boundary d p t →
  c.base = d.base → c.state = d.state → c.request = d.request → c.stack = d.stack →
  c.q.reset = d.q.reset → c.q.rpc = d.q.rpc → c.q.proposals = d.q.proposals →
  conn c.q = conn d.q → left c.q = left d.q → right c.q = right d.q → gossip c.q = gossip d.q →
  ∃ a b, Run c p s a ∧ Run d p t b ∧ startPath c = startPath d ∧
    StreamReset.RISCV64.events c.queue = StreamReset.RISCV64.events d.queue ∧
    rpcPath c = rpcPath d ∧ HeapFree.RISCV64.events c.rpc = HeapFree.RISCV64.events d.rpc ∧
    propsPath c = propsPath d ∧ HeapFree.RISCV64.events c.props = HeapFree.RISCV64.events d.props ∧
    postPath c = postPath d

def Results (post : Call → Mapping → Machine → Machine → Prop) : Prop :=
  ∀ c p s, Boundary c p s →
    ∃ t, Run c p s t ∧ post c p s t

def ReferenceClaim : Prop :=
  Results (fun c p s t => t.regs.get? .x10 = some 0#64 ∧ Matches c p s t)
def ABIClaim : Prop :=
  Results (fun c p s t => Stable p s t ∧ t.regs.get? .PC = some c.caller ∧ t.regs.get? .x2 = some c.stack ∧ t.regs.get? .x1 = some c.caller)
def MemoryClaim : Prop :=
  Results (fun c p s t => Footprint c p s t ∧ Safe c ∧ Discv5.Baseline.Equal StreamReset.RISCV64.requirements ∧
    Discv5.Baseline.Equal HeapFree.RISCV64.requirements)
def TerminationClaim : Prop :=
  Results (fun c p s t => cost c ≤ 2000 + 942*c.q.reset.nodes.length ∧ ∀ u, Run c p s u → u = t)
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
    StreamReset.RISCV64.requirements.timing ∧ HeapFree.RISCV64.requirements.timing ∧ PublicTraceClaim
  effects := EffectsClaim

end Libp2p.StreamFree.RISCV64
