import Models.PeerEvictRISCV64Contract

noncomputable section
namespace Libp2p.PeerEvict.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open MplexHeader.RISCV64 (physicalApart)
open VarintLength.RISCV64 (patchWord)

def Footprint (c : Call) (p : Mapping) (s t : Machine) : Prop :=
  ∀ a : Address, (∀ j < 16, a ≠ p.physical (c.frameBase + BitVec.ofNat 64 j)) →
    (∀ j < 8, a ≠ p.physical (c.output + BitVec.ofNat 64 j)) →
    (∀ i, selected c.q = some i → ∀ x, PeerRelease.RISCV64.Touched c.q.row
      (topicRow c.rows c.q i) (peer c.peers i) x → a ≠ p.physical x) →
    t.mem[a.toNat]? = s.mem[a.toNat]?

def Allowed (c : Call) (o : Observation) : Prop :=
  ∀ a n, o.data = some (a,n) →
    Span c.wholeFrame a n ∨ Span c.out a n ∨ Span c.arg a n ∨
    ∃ i < c.q.count, Span (c.record i) a n ∨ (selected c.q = some i ∧ Span (c.row i) a n)

def Safe (c : Call) : Prop := ∀ o ∈ events c, Allowed c o

def timingSafe (instruction : instruction) : Bool :=
  match instruction with
  | .BTYPE (_,_,_,.BLTU) | .LOAD (_,_,_,false,8) | .STORE (_,_,_,8) | .BTYPE (_,_,_,.BNE)
  | .SHIFTIOP (_,_,_,.SLLI) | .RTYPE (_,_,_,.SLTU) | .LOAD (_,_,_,true,4)
  | .MUL (_,_,_,_) | .LOAD (_,_,_,true,1) | .RTYPE (_,_,_,.SUB) | .BTYPE (_,_,_,.BEQ) | .RTYPE (_,_,_,.ADD)
  | .ITYPE (_,_,_,.ADDI) | .JAL (_, .Regidx 1) | .JAL (_, .Regidx 0) | .JALR (0, .Regidx 1, .Regidx 0) => true
  | _ => false

def PublicTraceClaim : Prop := ∀ c p s t, Boundary c p s → Boundary c p t →
  ∃ a b, Run c p s a ∧ Run c p t b ∧
    ∀ u v, Run c p s u → Run c p t v →
      mappedBytes (p.view u) c.output 8 = mappedBytes (p.view v) c.output 8

def Results (post : Call → Mapping → Machine → Machine → Prop) : Prop :=
  ∀ c p s, Boundary c p s →
    ∃ t, Run c p s t ∧ post c p s t

def ReferenceClaim : Prop :=
  Results (fun c p s t => t.regs.get? .x10 = some 0#64 ∧ mappedBytes (p.view t) c.output 8 = result c.q ∧ Best c.q 0 (selected c.q) ∧ t.mem = (expected c p s).mem)
def ABIClaim : Prop :=
  Results (fun c p s t => Stable p s t ∧ t.regs.get? .PC = some c.caller ∧ t.regs.get? .x2 = some c.stack ∧ t.regs.get? .x1 = some c.caller)
def MemoryClaim : Prop :=
  Results (fun c p s t => Footprint c p s t ∧ Safe c)
def TerminationClaim : Prop :=
  Results (fun c p s t => (events c).length ≤ 13*c.q.count+6*c.q.row.count+32 ∧ ∀ u, Run c p s u → u = t)
def DisclosureClaim : Prop :=
  Results (fun c p s t => t.regs.get? .x10 = some 0#64 ∧ mappedBytes (p.view t) c.output 8 = result c.q ∧ t.mem = (expected c p s).mem)
def EffectsClaim : Prop :=
  Results (fun c p s t => Stable p s t ∧ t.regs.get? .PC = some c.caller ∧ t.regs.get? .x2 = some c.stack ∧ t.regs.get? .x1 = some c.caller ∧ t.mem = (expected c p s).mem)

def requirements : Discv5.Baseline.Requirements where
  image := image.map UInt8.ofBitVec
  reference := ReferenceClaim
  abi := ABIClaim ∧ Discv5.Baseline.Equal PeerRelease.RISCV64.requirements
  memorySafety := MemoryClaim
  termination := TerminationClaim
  concurrency := MemoryClaim ∧ EffectsClaim
  publicTrace := PublicTraceClaim
  disclosure := DisclosureClaim
  timing := sites.all (fun s => timingSafe s.scalar) = true ∧ PublicTraceClaim
  effects := EffectsClaim

end Libp2p.PeerEvict.RISCV64
