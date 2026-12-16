import Models.GossipOutReadyRISCV64Contract

noncomputable section
namespace Libp2p.GossipOutReady.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open MplexHeader.RISCV64 (physicalApart)
open VarintLength.RISCV64 (patchWord)

def Footprint (c : Call) (p : Mapping) (s t : Machine) : Prop :=
  ∀ a : Address, (∀ x, c.owned x → a ≠ p.physical x) → t.mem[a.toNat]? = s.mem[a.toNat]?

def Permitted (c : Call) (os : List Observation) :=
  ∀ o ∈ os, ∀ a n, o.data = some (a,n) → c.allowed a n
def LoopSafe (c : Call) : Word → List Entry → Prop
  | _, [] => Permitted c (epilogue c)
  | a, x::xs => Permitted c (invoke c a) ∧
    (decision x ≠ 0 → Permitted c (dispatch c) ∧ GSSendSub.RISCV64.Safe (c.inner x)) ∧
    Permitted c (resumeTrace c) ∧ LoopSafe c (a+456) xs
def Safe (c : Call) : Prop := Permitted c (initial c) ∧
  (advertise c.q ≠ 0 → Permitted c (extensionTrace c) ∧ GSSendExt.RISCV64.Safe c.ext) ∧
  Permitted c (enter c) ∧ LoopSafe c c.q.start c.q.rows

def timingSafe (i : instruction) : Bool :=
  match i with
  | .RTYPE (_,_,_,.AND) | .RTYPE (_,_,_,.OR) | .SHIFTIOP (_,_,_,.SRLI)
  | .RTYPE (_,_,_,.ADD) | .JAL (_, .Regidx 0) | .BTYPE (_,_,_,.BEQ) => true
  | _ => GSSendSub.RISCV64.timingSafe i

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
  Results (fun c p s t => Footprint c p s t ∧ Safe c ∧ Discv5.Baseline.Equal GSSendExt.RISCV64.requirements ∧ Discv5.Baseline.Equal GSSendSub.RISCV64.requirements)
def TerminationClaim : Prop :=
  Results (fun c p s t => (events c).length ≤ 4050 + 7050*c.q.rows.length ∧ ∀ u, Run c p s u → u = t)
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
    GSSendExt.RISCV64.requirements.timing ∧ GSSendSub.RISCV64.requirements.timing ∧ PublicTraceClaim
  effects := EffectsClaim

end Libp2p.GossipOutReady.RISCV64
