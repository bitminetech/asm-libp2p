import Models.GSIDontWantRISCV64Contract

noncomputable section
namespace Libp2p.GSIDontWant.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord)

def Footprint (c : Call) (p : Mapping) (s t : Machine) : Prop :=
  ∀ a : Address, (∀ x, c.owned x → a ≠ p.physical x) → t.mem[a.toNat]? = s.mem[a.toNat]?

def Permitted (c : Call) (os : List Observation) :=
  ∀ o ∈ os, ∀ a n, o.data = some (a,n) → c.allowed a n

def SafeRows (c : Call) : Word → Word → List Entry → Prop
  | _, _, [] => True
  | a, d, _::xs => Permitted c (tagPath c a) ∧ Permitted c (flagsPath c a) ∧
    Permitted c (streamPath c a) ∧ Permitted c (memberPath c d) ∧
    SafeRows c (a+184) (d+c.q.stride) xs

def Safe (c : Call) : Prop :=
  Permitted c (startPath c) ∧
  Permitted c (thresholdPath c) ∧
  Permitted c (beginScanPath c) ∧
  Permitted c (testPath c) ∧
  Permitted c (senderPath c) ∧
  Permitted c (partialPath c) ∧
  Permitted c (sendPath c) ∧
  Permitted c (restorePath c) ∧
  Permitted c (advancePath c) ∧
  Permitted c (exitPath c) ∧
  (active c.q → SafeRows c c.q.start c.q.first c.q.rows)

def report (c : Call) : Block → List Observation
  | .code path => path
  | .transmit x => GSSendIds.RISCV64.events (sendCall c x)
def budget : Block → Nat
  | .code path => path.length
  | .transmit x => 1000000 + 8 * (GSSendIds.payload x.packet).length

def timingSafe (i : instruction) : Bool :=
  match i with
  | .ITYPE (_,_,_,.ANDI) | .RTYPE (_,_,_,.AND) => true
  | _ => GSSendIds.RISCV64.timingSafe i

def PublicTraceClaim : Prop := ∀ c p s t, Boundary c p s → Boundary c p t →
  ∃ a b, Run c p s a ∧ Run c p t b ∧
    ∀ u v, Run c p s u → Run c p t v → u.regs.get? .x10 = v.regs.get? .x10

def Results (post : Call → Mapping → Machine → Machine → Prop) : Prop :=
  ∀ c p s, Boundary c p s →
    ∃ t, Run c p s t ∧ post c p s t

def ReferenceClaim : Prop :=
  Results (fun c p s t => t.regs.get? .x10 = some 0#64 ∧ Outcome c.q ∧ t.mem = (result c p s).mem)
def ABIClaim : Prop :=
  Results (fun c p s t => Stable p s t ∧ t.regs.get? .PC = some c.caller ∧ t.regs.get? .x2 = some c.stack ∧ t.regs.get? .x1 = some c.caller)
def MemoryClaim : Prop :=
  Results (fun c p s t => Footprint c p s t ∧ Safe c) ∧ Discv5.Baseline.Equal GSSendIds.RISCV64.requirements
def TerminationClaim : Prop :=
  Results (fun c p s t => ((route c).flatMap (report c)).length ≤ ((route c).map budget).sum ∧ ∀ u, Run c p s u → u = t)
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
    GSSendIds.RISCV64.requirements.timing ∧ PublicTraceClaim
  effects := EffectsClaim

end Libp2p.GSIDontWant.RISCV64
