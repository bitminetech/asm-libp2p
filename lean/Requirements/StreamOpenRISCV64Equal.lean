import Models.StreamOpenRISCV64Contract

noncomputable section
namespace Libp2p.StreamOpen.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord)

def Footprint (c : Call) (p : Mapping) (s t : Machine) : Prop :=
  ∀ a : Address, (∀ x, c.owned x → a ≠ p.physical x) → t.mem[a.toNat]? = s.mem[a.toNat]?

def Permitted (c : Call) (os : List Observation) :=
  ∀ o ∈ os, ∀ a n, o.data = some (a,n) → c.allowed a n
def timingSafe : instruction → Bool
  | .UTYPE (_,_,.AUIPC) | .ITYPE (_,_,_,.ANDI) | .JAL (_, .Regidx 0) => true
  | i => StreamNew.RISCV64.timingSafe i

def Safe (c : Call) : Block → Prop
  | .code os => Permitted c os
  | .alloc => StreamNew.RISCV64.Safe c.alloc
  | .greet => StreamMsOut.RISCV64.Safe c.greet
  | .offer => StreamPropose.RISCV64.Safe c.offer
  | .dispose => StreamFree.RISCV64.Safe c.dispose
  | .drop => HeapFree.RISCV64.Safe c.drop

def cost (c : Call) : Block → Nat
  | .code xs => xs.length
  | .alloc => StreamNew.RISCV64.cost c.alloc
  | .greet => StreamMsOut.RISCV64.steps c.greet
  | .offer => StreamPropose.RISCV64.steps c.offer
  | .dispose => StreamFree.RISCV64.cost c.dispose
  | .drop => (HeapFree.RISCV64.events c.drop).length

def budget (c : Call) : Block → Nat
  | .code xs => xs.length
  | .alloc => 1350 + 11*(create c.q).table.heads.length
  | .greet => 2700 + 7*(hello c.q).bytes.length + 6*(hello c.q).frame.length
  | .offer => 4700
  | .dispose => 2000 + 942*c.q.cleanup.reset.nodes.length
  | .drop => 930

def Matches (c : Call) (p : Mapping) (s t : Machine) := t.mem = (result c p s).mem
def changeBytes (c : Call) (bytes : List Byte) :=
  {c with q := {c.q with offer := {c.q.offer with bytes := bytes}}}

def PublicTraceClaim : Prop := ∀ c p s t bytes,
  Boundary c p s → Boundary (changeBytes c bytes) p t → c.q.offer.bytes.length = bytes.length →
  let d := changeBytes c bytes
  ∃ x y, Run c p s x ∧ Run d p t y ∧ route c = route d ∧
    StreamNew.RISCV64.stages c.alloc = StreamNew.RISCV64.stages d.alloc ∧
    StreamNew.RISCV64.lookupTrace c.alloc = StreamNew.RISCV64.lookupTrace d.alloc ∧
    StreamMsOut.RISCV64.events c.greet = StreamMsOut.RISCV64.events d.greet ∧
    (.offer ∈ route c → StreamPropose.RISCV64.events c.offer = StreamPropose.RISCV64.events d.offer) ∧
    c.dispose = d.dispose ∧ c.drop = d.drop

def Results (post : Call → Mapping → Machine → Machine → Prop) : Prop :=
  ∀ c p s, Boundary c p s →
    ∃ t, Run c p s t ∧ post c p s t

def ReferenceClaim : Prop :=
  Results (fun c p s t => t.regs.get? .x10 = some 0#64 ∧ Correct c.q ∧ Matches c p s t)
def ABIClaim : Prop :=
  Results (fun c p s t => Stable p s t ∧ t.regs.get? .PC = some c.caller ∧ t.regs.get? .x2 = some c.stack ∧ t.regs.get? .x1 = some c.caller)
def MemoryClaim : Prop :=
  Results (fun c p s t => Footprint c p s t ∧ (∀ k ∈ route c, Safe c k) ∧
    Discv5.Baseline.Equal StreamNew.RISCV64.requirements ∧
    Discv5.Baseline.Equal StreamMsOut.RISCV64.requirements ∧
    Discv5.Baseline.Equal StreamPropose.RISCV64.requirements ∧
    Discv5.Baseline.Equal StreamFree.RISCV64.requirements ∧
    Discv5.Baseline.Equal HeapFree.RISCV64.requirements)
def TerminationClaim : Prop :=
  Results (fun c p s t => ((route c).map (cost c)).sum ≤ ((route c).map (budget c)).sum ∧ ∀ u, Run c p s u → u = t)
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
    StreamNew.RISCV64.requirements.timing ∧
    StreamMsOut.RISCV64.requirements.timing ∧
    StreamPropose.RISCV64.requirements.timing ∧
    StreamFree.RISCV64.requirements.timing ∧
    HeapFree.RISCV64.requirements.timing ∧ PublicTraceClaim
  effects := EffectsClaim

end Libp2p.StreamOpen.RISCV64
