import Models.OnTopicParamsRISCV64Contract
import Requirements.HeapFreeRISCV64Equal

noncomputable section
namespace Libp2p.OnTopicParams.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open MplexHeader.RISCV64 (physicalApart)
open VarintLength.RISCV64 (patchWord)

def Footprint (c : Call) (p : Mapping) (s t : Machine) : Prop :=
  ∀ a : Address, (∀ x, c.owned x → a ≠ p.physical x) → t.mem[a.toNat]? = s.mem[a.toNat]?

def Safe (c : Call) : Prop :=
  (∀ o ∈ searchEvents c, ∀ a n, o.data = some (a,n) →
    TopicGet.Scan.RISCV64.Borrowed c.q.toRequest c.state c.key a n ∧
    (Span c.buf a n ∨ Span ⟨c.key,272⟩ a n)) ∧
  ∀ o ∈ events c, ∀ a n, o.data = some (a,n) → c.readable a n ∨ (n = 8 ∧ c.writable a)

def timingSafe (instruction : instruction) : Bool :=
  match instruction with
  | .MUL (_,_,_,_) | .LOAD (_,_,_,true,1) | .STORE (_,_,_,1)
  | .LOAD (_,_,_,false,8) | .STORE (_,_,_,8) | .BTYPE (_,_,_,.BEQ) | .RTYPE (_,_,_,.ADD)
  | .ITYPE (_,_,_,.ORI) | .ITYPE (_,_,_,.ANDI)
  | .ITYPE (_,_,_,.ADDI) | .JAL (_, .Regidx 0) | .RTYPE (_,_,_,.SUB) | .BTYPE (_,_,_,.BNE)
  | .BTYPE (_,_,_,.BLTU) | .BTYPE (_,_,_,.BGEU) | .JALR (0, .Regidx 1, .Regidx 0) => true
  | _ => false

def PublicTraceClaim : Prop := ∀ c p s t, Boundary c p s → Boundary c p t →
  ∃ a b, Run c p s a ∧ Run c p t b ∧
    ∀ u v, Run c p s u → Run c p t v → u.regs.get? .x10 = v.regs.get? .x10

def Results (post : Call → Mapping → Machine → Machine → Prop) : Prop :=
  ∀ c p s, Boundary c p s →
    ∃ t, Run c p s t ∧ post c p s t

def ReferenceClaim : Prop :=
  Results (fun c p s t => t.regs.get? .x10 = some (status c.q) ∧ Outcome c.q ∧ t.mem = (result c p s).mem)
def ABIClaim : Prop :=
  Results (fun c p s t => Stable p s t ∧ t.regs.get? .PC = some c.caller ∧ t.regs.get? .x2 = s.regs.get? .x2 ∧ t.regs.get? .x1 = some c.caller)
def MemoryClaim : Prop :=
  Results (fun c p s t => Footprint c p s t ∧ Safe c)
def TerminationClaim : Prop :=
  Results (fun c p s t => (searchEvents c).length + (events c).length ≤
    (8*c.q.count+17)*c.q.entries.length+400 ∧ ∀ u, Run c p s u → u = t)
def DisclosureClaim : Prop :=
  Results (fun c p s t => t.regs.get? .x10 = some (status c.q) ∧ t.mem = (result c p s).mem)
def EffectsClaim : Prop :=
  Results (fun c p s t => Stable p s t ∧ t.regs.get? .PC = some c.caller ∧ t.regs.get? .x2 = s.regs.get? .x2 ∧ t.regs.get? .x1 = some c.caller ∧ t.mem = (result c p s).mem)

def requirements : Discv5.Baseline.Requirements where
  image := fullImage.map UInt8.ofBitVec
  reference := ReferenceClaim
  abi := ABIClaim
  memorySafety := MemoryClaim
  termination := TerminationClaim
  concurrency := MemoryClaim ∧ EffectsClaim
  publicTrace := PublicTraceClaim
  disclosure := DisclosureClaim
  timing := (TopicGet.Scan.RISCV64.sites.all (fun s => timingSafe s.scalar) &&
    sites.all (fun s => timingSafe s.scalar)) = true ∧
    PublicTraceClaim
  effects := EffectsClaim

end Libp2p.OnTopicParams.RISCV64
