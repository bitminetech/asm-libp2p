import Requirements.MplexEmitRISCV64ABI
noncomputable section
namespace Libp2p.MplexEmit.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchByte patchWord)


attribute [local instance] placement

/-- Division is restricted to the public stream ID and the constant radix ten. -/
def timingSafe : instruction → Bool
  | .LOAD _ | .STORE _ | .ITYPE (_, _, _, .ADDI) | .RTYPE (_, _, _, .ADD)
  | .JALR _ | .ITYPE (_,_,_,.ANDI) | .JAL (_, .Regidx 0) | .JAL (_, .Regidx 1) | .BTYPE (_,_,_,.BEQ)
  | .ITYPE (_,_,_,.ORI) | .UTYPE (_,_,.LUI) | .RTYPE (_,_,_,.SUB)
  | .RTYPE (_,_,_,.OR) | .DIV (_,_,_,true) | .REM (_,_,_,true)
  | .SHIFTIOP (3,_,_,.SLLI) | .BTYPE (_,_,_,.BLTU)
  | .BTYPE (_,_,_,.BNE) | .BTYPE (_,_,_,.BGEU) => true
  | _ => false


def Within (base stack input output result : Word) (q : Request) (a : Word) (n : Nat) :=
  (n = 8 ∧ ∃ k, Fits q k ∧ a = base+word k) ∨
  (∃ j, j+n ≤ 224 ∧ a = stack+word j) ∨
  (n = 8 ∧ (a = input ∨ a = input+8 ∨ a = input+16 ∨ a = input+24 ∨ a = result)) ∨
  (∃ i, i+n ≤ span q ∧ a = output+word i)

def SiteSafe (base stack input output result : Word) (q : Request) (o : Observation) :=
  ∀ a n, o.data = some (a,n) → Within base stack input output result q a n

def Safe (c : Call) (e : Edge) :=
  ∀ o ∈ traceAt c.base c.state c.frame c.request c.actions c.receipt c.q e,
    SiteSafe c.state c.frame c.request c.actions c.receipt c.q o

def ChildBound (p : Mapping) (x : Machine) (v : Invocation) : Prop :=
  match v.job with
  | .header _ => (MplexHeader.RISCV64.callTrace p x (mplex_headerBase v.base) v.first).length ≤ 147
  | .consume res t => (ChunkTake.RISCV64.events (chunk_takeCall v res t)).length ≤ 980 + 8*(ChunkTake.count t).toNat

def Bounded (c : Call) (p : Mapping) (e : Edge) :=
  (traceAt c.base c.state c.frame c.request c.actions c.receipt c.q e).length ≤ 288 ∧
  ∀ j, e.job c.q = some j → ∀ x y,
    Child p (c.instanceAt e j) x y →
    ChildBound p x (c.instanceAt e j)


/-- The Sail trace and every child trace are functions of the public call,
independent of the placement of RAM, stack contents and payload bytes. -/
def SharedTrace (v : Invocation) (p p' : Mapping) (l u : Machine) : Prop :=
  match v.job with
  | .header _ => MplexHeader.RISCV64.callTrace p l (mplex_headerBase v.base) v.first =
      MplexHeader.RISCV64.callTrace p' u (mplex_headerBase v.base) v.first
  | .consume _ _ => True

def PublicTraceClaim : Prop :=
  (@MplexHeader.RISCV64.placedRequirements placement).publicTrace ∧
  ChunkTake.RISCV64.requirements.publicTrace ∧
  ∀ c p p' s t,
  Boundary c p s → Boundary c p' t →
  ∃ x y, Run c p s x ∧ Run c p' t y ∧
    ∀ e ∈ route c.q c.initial, ∀ j, e.job c.q = some j → ∀ l m u v,
      Child p (c.instanceAt e j) l m → Child p' (c.instanceAt e j) u v →
      Loaded p (c.instanceAt e j) l ∧ Loaded p' (c.instanceAt e j) u ∧
      CallRun p (c.instanceAt e j) l m ∧ CallRun p' (c.instanceAt e j) u v ∧
      SharedTrace (c.instanceAt e j) p p' l u

def Results (post : Call → Mapping → Machine → Machine → Prop) : Prop :=
  ∀ c p s, Boundary c p s → ∃ t, Run c p s t ∧ post c p s t

def ReferenceClaim := Results (fun c p s t =>
  t.regs.get? .x10 = some 0 ∧ Agree p c.scratch (outcome c p s) t ∧ (∀ a : Address, (∀ x, c.owned x → a ≠ p.physical x) → t.mem[a.toNat]? = s.mem[a.toNat]?))
def ABIClaim := Results (fun c p s t => Preserved c p s t)
def MemoryClaim := Results (fun c p s t => (∀ a : Address, (∀ x, c.owned x → a ≠ p.physical x) → t.mem[a.toNat]? = s.mem[a.toNat]?) ∧
  (∀ e ∈ route c.q c.initial, Safe c e) ∧
  Discv5.Baseline.Equal (@MplexHeader.RISCV64.placedRequirements placement) ∧
  Discv5.Baseline.Equal ChunkTake.RISCV64.requirements)
def TerminationClaim := Results (fun c p s t =>
  (route c.q c.initial).length ≤ budget c.q ∧
  (∀ e ∈ route c.q c.initial, Bounded c p e) ∧
  ∀ u, Run c p s u → u = t)
def EffectsClaim := Results (fun c p s t => Preserved c p s t ∧ (∀ a : Address, (∀ x, c.owned x → a ≠ p.physical x) → t.mem[a.toNat]? = s.mem[a.toNat]?))

def requirements : Discv5.Baseline.Requirements where
  image := image.map UInt8.ofBitVec
  reference := ReferenceClaim
  abi := ABIClaim
  memorySafety := MemoryClaim
  termination := TerminationClaim
  concurrency := MemoryClaim ∧ EffectsClaim
  disclosure := ReferenceClaim ∧ EffectsClaim
  publicTrace := PublicTraceClaim
  timing := sites.all (fun x => timingSafe x.scalar) = true ∧
    (@MplexHeader.RISCV64.placedRequirements placement).timing ∧
    ChunkTake.RISCV64.requirements.timing ∧ PublicTraceClaim
  effects := EffectsClaim

end Libp2p.MplexEmit.RISCV64
