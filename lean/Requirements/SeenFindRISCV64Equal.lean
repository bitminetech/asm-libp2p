import Models.SeenFindRISCV64Contract

noncomputable section
namespace Libp2p.SeenFind.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open MplexHeader.RISCV64 (physicalApart)
open IdxFind (Request DataAt SameLayout)
open IdxFind.RISCV64 (Borrowed OutByte)
open VarintLength.RISCV64 (patchWord)

def Footprint (c : Call) (p : Mapping) (s t : Machine) : Prop :=
  ∀ a : Address, (∀ i < 32, a ≠ p.physical (c.slot i)) →
    (∀ i < 8, a ≠ p.physical (c.output + BitVec.ofNat 64 i)) →
    t.mem[a.toNat]? = s.mem[a.toNat]?

def Safe (c : Call) : Prop :=
  ∀ o ∈ events c, ∀ a n, o.data = some (a,n) →
    Span c.wholeFrame a n ∨ Span c.out a n ∨ Span c.state a n ∨ Span c.arg a n

def timingSafe (instruction : instruction) : Bool :=
  match instruction with
  | .LOAD (_,_,_,false,8) | .STORE (_,_,_,8) | .BTYPE (_,_,_,.BNE)
  | .SHIFTIOP (_,_,_,.SLLI) | .RTYPE (_,_,_,.SLTU) | .LOAD (_,_,_,true,4)
  | .MUL (_,_,_,_) | .LOAD (_,_,_,true,1) | .RTYPE (_,_,_,.SUB) | .BTYPE (_,_,_,.BEQ) | .RTYPE (_,_,_,.ADD)
  | .ITYPE (_,_,_,.ADDI) | .JAL (_, .Regidx 1) | .JAL (_, .Regidx 0) | .JALR (0, .Regidx 1, .Regidx 0) => true
  | _ => false

def PublicTraceClaim : Prop := ∀ c d p s t, Boundary c p s → Boundary d p t →
  SameLayout c.q d.q → c.base = d.base → c.stack = d.stack →
  c.node = d.node → c.input = d.input → c.output = d.output →
  ∃ a b, Run c p s a ∧ Run d p t b ∧ events c = events d

def Results (post : Call → Mapping → Machine → Machine → Prop) : Prop :=
  ∀ c p s, Boundary c p s →
    ∃ t, Run c p s t ∧ post c p s t

def ReferenceClaim : Prop :=
  Results (fun c p _s t => t.regs.get? .x10 = some 0#64 ∧ mappedBytes (p.view t) c.output 8 = reference c.q ∧ Outcome c.q)
def ABIClaim : Prop :=
  Results (fun c p s t => Stable p s t ∧ t.regs.get? .PC = some c.caller ∧ t.regs.get? .x2 = some c.stack ∧ t.regs.get? .x1 = some c.caller)
def MemoryClaim : Prop :=
  Results (fun c p s t => Footprint c p s t ∧ Safe c)
def TerminationClaim : Prop :=
  Results (fun c p s t => (events c).length ≤ (10*c.q.count+22)*c.q.entries.length + 40 ∧ ∀ u, Run c p s u → u = t)
def DisclosureClaim : Prop :=
  Results (fun c p s t => t.regs.get? .x10 = some 0#64 ∧ mappedBytes (p.view t) c.output 8 = reference c.q ∧ t.mem = (expected c p s).mem)
def EffectsClaim : Prop :=
  Results (fun c p s t => Stable p s t ∧ t.regs.get? .PC = some c.caller ∧ t.regs.get? .x2 = some c.stack ∧ t.regs.get? .x1 = some c.caller ∧ t.mem = (expected c p s).mem)

def requirements : Discv5.Baseline.Requirements where
  image := image.map UInt8.ofBitVec
  reference := ReferenceClaim
  abi := ABIClaim ∧ Discv5.Baseline.Equal IdxFind.RISCV64.requirements
  memorySafety := MemoryClaim
  termination := TerminationClaim
  concurrency := MemoryClaim ∧ EffectsClaim
  publicTrace := PublicTraceClaim
  disclosure := DisclosureClaim
  timing := sites.all (fun s => timingSafe s.scalar) = true ∧ PublicTraceClaim
  effects := EffectsClaim

end Libp2p.SeenFind.RISCV64
