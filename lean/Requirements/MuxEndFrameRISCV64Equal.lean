import Models.MuxEndFrameRISCV64Contract

noncomputable section
namespace Libp2p.MuxEndFrame.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open MplexHeader.RISCV64 (physicalApart)
open VarintLength.RISCV64 (patchWord)

def Footprint (c : Call) (p : Mapping) (s t : Machine) : Prop :=
  ∀ a : Address, (∀ x, c.owned x → a ≠ p.physical x) → t.mem[a.toNat]? = s.mem[a.toNat]?

def Permitted (c : Call) (os : List Observation) :=
  ∀ o ∈ os, ∀ a n, o.data = some (a,n) → c.allowed a n
def Safe (c : Call) : Prop := Permitted c (route c) ∧
  (matched c.q → StreamKill.RISCV64.Safe c.inner) ∧ (finish c.q → StreamRemoteFin.RISCV64.Safe c.remote) ∧
  Permitted c (resume c ++ epilogue c)

def timingSafe (i : instruction) : Bool :=
  match i with
  | .BTYPE (_,_,_,.BGEU) | .BTYPE (_,_,_,.BEQ) | .RTYPE (_,_,_,.SUB) | .BTYPE (_,_,_,.BNE) | .BTYPE (_,_,_,.BLTU) => true
  | _ => StreamKill.RISCV64.timingSafe i

def PublicTraceClaim : Prop := ∀ c p q s t, Boundary c p s → Boundary c q t →
  ∃ a b, Run c p s a ∧ Run c q t b ∧
    ∀ u v, Run c p s u → Run c q t v → u.regs.get? .x10 = v.regs.get? .x10

def Results (post : Call → Mapping → Machine → Machine → Prop) : Prop :=
  ∀ c p s, Boundary c p s →
    ∃ t, Run c p s t ∧ post c p s t

def ReferenceClaim : Prop :=
  Results (fun c p s t => t.regs.get? .x10 = some 0#64 ∧ Outcome c.q ∧ t.mem = (result c p s).mem)
def ABIClaim : Prop :=
  Results (fun c p s t => Stable p s t ∧ t.regs.get? .PC = some c.caller ∧ t.regs.get? .x2 = some c.stack ∧ t.regs.get? .x1 = some c.caller)
def MemoryClaim : Prop :=
  Results (fun c p s t => Footprint c p s t ∧ Safe c ∧ Discv5.Baseline.Equal StreamKill.RISCV64.requirements ∧
    Discv5.Baseline.Equal StreamRemoteFin.RISCV64.requirements)
def cost (c : Call) := (route c).length + (if matched c.q then StreamKill.RISCV64.cost c.inner else
    if finish c.q then (StreamRemoteFin.RISCV64.events c.remote).length else 0) + (resume c).length +
  (epilogue c).length

def TerminationClaim : Prop :=
  Results (fun c p s t => cost c ≤ 2100 + 942*c.q.kill.reset.nodes.length ∧ ∀ u, Run c p s u → u = t)
def DisclosureClaim : Prop :=
  Results (fun c p s t => t.regs.get? .x10 = some 0#64 ∧ t.mem = (result c p s).mem)
def EffectsClaim : Prop :=
  Results (fun c p s t => Stable p s t ∧ t.regs.get? .PC = some c.caller ∧ t.regs.get? .x2 = some c.stack ∧ t.regs.get? .x1 = some c.caller ∧ t.mem = (result c p s).mem)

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
    StreamKill.RISCV64.requirements.timing ∧ StreamRemoteFin.RISCV64.requirements.timing ∧ PublicTraceClaim
  effects := EffectsClaim

end Libp2p.MuxEndFrame.RISCV64
