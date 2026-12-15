import Models.ConnOutRISCV64Contract

noncomputable section
namespace Libp2p.ConnOut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open MplexHeader.RISCV64 (physicalApart)
open VarintLength.RISCV64 (patchWord)

def Footprint (c : Call) (p : Mapping) (s t : Machine) : Prop :=
  ∀ a : Address, (∀ j < 176, a ≠ p.physical (address c.frameBase j)) →
    (fits c.q → (∀ j < 8, a ≠ p.physical (address (c.conn+152) j)) ∧
      (c.q.transport = false → ∀ j < 8, a ≠ p.physical (address (c.conn+1624) j)) ∧
      (∀ j < c.q.message.total, a ≠ p.physical (address (dest c.conn c.q) j))) →
    t.mem[a.toNat]? = s.mem[a.toNat]?

def localTrace (c : Call) := initial c ++ between c ++ afterCall c

def Allowed (c : Call) (o : Observation) : Prop :=
  ∀ a n, o.data = some (a,n) → Span c.wholeFrame a n ∨
    (fits c.q ∧ n = 1 ∧ ∃ j < c.q.message.total, a = address (dest c.conn c.q) j ∧ c.state.Contains a)
def Safe (c : Call) : Prop := ∀ o ∈ localTrace c, Allowed c o

def timingSafe : instruction → Bool
  | .LOAD (_,_,_,false,8) | .STORE (_,_,_,8) | .BTYPE (_,_,_,.BNE)
  | .LOAD (_,_,_,true,1) | .STORE (_,_,_,1) | .BTYPE (_,_,_,.BEQ) | .RTYPE (_,_,_,.ADD)
  | .ITYPE (_,_,_,.ADDI) | .JAL (_, .Regidx 1) | .JAL (_, .Regidx 0) | .JALR (0, .Regidx 1, .Regidx 0) => true
  | _ => false

def encodingTrace (c : Call) := MsPut.RISCV64.publicTrace c.encoder c.slice c.src c.buf c.q.message

def count (c : Call) := (localTrace c).length + (encodingTrace c).length +
  (NoiseOut.RISCV64.trace c.noise).length

def PublicTraceClaim : Prop := ∀ c d p s t, Boundary c p s → Boundary d p t →
  SamePublic c.q d.q → c.base = d.base → c.conn = d.conn → c.src = d.src → c.slice = d.slice →
  c.stack = d.stack → ∃ a b, Run c p s a ∧ Run d p t b ∧
    initial c = initial d ∧ encodingTrace c = encodingTrace d ∧ between c = between d ∧
    NoiseOut.RISCV64.trace c.noise = NoiseOut.RISCV64.trace d.noise ∧ afterCall c = afterCall d

def Results (post : Call → Mapping → Machine → Machine → Prop) : Prop :=
  ∀ c p s, Boundary c p s → ∃ t, Run c p s t ∧ post c p s t

def ReferenceClaim : Prop := Results (fun c p s t =>
  t.regs.get? .x10 = some (status c.q) ∧ t.mem = (expected c p s).mem ∧
  (fits c.q → status c.q = 0 ∧ ∃ next, reservation c.q = .reserved c.q.used next ∧
    NoiseOut.Valid next ∧ next.used = c.q.used + (wire c.q).length) ∧
  (¬fits c.q → status c.q = 1 ∧ ∀ a, c.state.Contains a → (p.view t).byteAt a = (p.view s).byteAt a))

def ABIClaim : Prop := Results (fun c p s t => Stable p s t ∧ t.regs.get? .PC = some c.caller ∧
  t.regs.get? .x2 = some c.stack ∧ t.regs.get? .x1 = some c.caller)
def MemoryClaim : Prop := Results (fun c p s t => Footprint c p s t ∧ Safe c)
def TerminationClaim : Prop := Results (fun c p s t =>
  count c ≤ 14*c.q.message.count+70 ∧ ∀ u, Run c p s u → u = t)
def DisclosureClaim : Prop := Results (fun c p s t =>
  t.regs.get? .x10 = some (status c.q) ∧ t.mem = (expected c p s).mem ∧ t.sailOutput = s.sailOutput)
def EffectsClaim : Prop := Results (fun c p s t => Stable p s t ∧ t.regs.get? .PC = some c.caller ∧
  t.regs.get? .x2 = some c.stack ∧ t.regs.get? .x1 = some c.caller ∧ t.mem = (expected c p s).mem)

def requirements : Discv5.Baseline.Requirements where
  image := image.map UInt8.ofBitVec
  reference := ReferenceClaim
  abi := ABIClaim ∧ Discv5.Baseline.Equal MsPut.RISCV64.requirements ∧
    Discv5.Baseline.Equal NoiseOut.RISCV64.requirements
  memorySafety := MemoryClaim
  termination := TerminationClaim
  concurrency := MemoryClaim ∧ EffectsClaim
  publicTrace := PublicTraceClaim
  disclosure := DisclosureClaim
  timing := sites.all (fun s => timingSafe s.scalar) = true ∧ PublicTraceClaim
  effects := EffectsClaim

end Libp2p.ConnOut.RISCV64
