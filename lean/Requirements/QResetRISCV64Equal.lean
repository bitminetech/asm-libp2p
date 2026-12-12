import Requirements.QResetRISCV64

noncomputable section
namespace Libp2p.QReset.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open QEvent.RISCV64 (Machine Observation)
open VarintLength.RISCV64 (applyPeerWrites)

variable [placement : Placement]

def Run (c : Call) (s t : Machine) : Prop := Retires c (trace c) s t

def AllowedPhysical (c : Call) (p : Mapping) (a : Address) : Prop :=
  ∃ word, c.writable word ∧ ∃ i < 8, a = p.physical word + BitVec.ofNat 64 i

def Accessible (c : Call) (a : Address) : Prop :=
  c.frame.Contains a ∨ c.state.Contains a ∨ c.arg.Contains a

def ReferenceClaim : Prop := ∀ c p s, Entry c p s →
  ∃ t, Run c s t ∧ t.regs.get? .x10 = some (status c.request) ∧ t.mem = (result c p s).mem

def ABIClaim : Prop := ∀ c p s, Entry c p s →
  ∃ t, Run c s t ∧ t.regs.get? .PC = some c.returnPC ∧ t.regs.get? .x2 = some c.stack ∧
    t.regs.get? .x1 = some c.returnPC ∧
    ∀ reg, volatile reg = false → t.regs.get? reg = s.regs.get? reg

def MemoryClaim : Prop := ∀ c p s, Entry c p s →
  ∃ t, Run c s t ∧ t.mem = (result c p s).mem ∧ RAMFrame p.ordinary s t ∧
    (∀ e ∈ trace c, ∀ write a n, e.data = some (write, a, n) →
      ∀ i < n, Accessible c (a + BitVec.ofNat 64 i)) ∧
    (∀ a, ¬ AllowedPhysical c p a → t.mem[a.toNat]? = s.mem[a.toNat]?)

def TerminationClaim : Prop := ∀ c p s, Entry c p s →
  ∃ t, Run c s t ∧ t.regs.get? .PC = some c.returnPC ∧
    (∀ e ∈ trace c, e.pc ≠ c.returnPC) ∧ (∀ u, Run c s u → u = t)

def ConcurrencyClaim : Prop := ∀ c p s, Entry c p s → ∀ slots : List (List Peer),
  slots.length = (trace c).length + 1 → (∀ w ∈ slots.flatten, PeerSafe c p w.1) →
  ∃ t, Run c s t ∧ t.mem = (result c p s).mem ∧
    Interleaves c s (trace c) slots (applyPeerWrites t slots.flatten)

def PublicTraceClaim : Prop := ∀ c d p q s t, Entry c p s → Entry d q t →
  c.base = d.base → c.events = d.events → c.input = d.input → c.stack = d.stack →
  c.request.header = d.request.header →
  ∃ sf tf, Run c s sf ∧ Run d t tf ∧ trace c = trace d

def DisclosureClaim : Prop := ∀ c p s, Entry c p s →
  ∃ t, Run c s t ∧ t.regs.get? .x10 = some (status c.request) ∧ t.mem = (result c p s).mem ∧
    t.sailOutput = s.sailOutput ∧ t.tags = s.tags

def timingSafe : instruction → Bool
  | .ITYPE (_, _, _, .ADDI) | .RTYPE (_, _, _, .ADD) | .BTYPE (_, _, _, .BNE)
  | .JAL _ | .JALR _ | .LOAD _ | .STORE _ => true
  | _ => false

def TimingClaim : Prop := sites.all (fun site => timingSafe site.scalar) = true ∧
  QEvent.RISCV64.sites.all (fun site => QEvent.RISCV64.timingSafe site.scalar) = true ∧
  ∀ c p s, Entry c p s → ∃ t, Run c s t ∧ (trace c).length = if c.request.fits then 39 else 25

def EffectsClaim : Prop := ∀ c p s, Entry c p s →
  ∃ t, Run c s t ∧ t.sailOutput = s.sailOutput ∧ t.tags = s.tags ∧
    t.cycleCount = s.cycleCount ∧ t.choiceState = s.choiceState

def requirements : Discv5.Baseline.Requirements where
  image := image.map UInt8.ofBitVec
  reference := ReferenceClaim
  abi := ABIClaim
  memorySafety := MemoryClaim
  termination := TerminationClaim
  concurrency := ConcurrencyClaim
  publicTrace := PublicTraceClaim
  disclosure := DisclosureClaim
  timing := TimingClaim
  effects := EffectsClaim

end Libp2p.QReset.RISCV64
