import Requirements.WantsPartialRISCV64

namespace Libp2p.WantsPartial.RISCV64

open LeanRV64D
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open QEvent.RISCV64 (Machine)
open VarintLength.RISCV64 (applyPeerWrites)

abbrev AcrossEntries (claim : Call → Placement → Machine → Prop) :=
  ∀ c p s, Entry c p s → claim c p s

def ReferenceClaim : Prop := AcrossEntries fun c p s =>
  ∃ t, Run c s t ∧ t.regs.get? .x10 = some status ∧ t.mem = (finalState c p s).mem

def ABIClaim : Prop := AcrossEntries fun c _ s =>
  ∃ t, Run c s t ∧ t.regs.get? .PC = some c.stop ∧ t.regs.get? .x2 = some c.stack ∧
    t.regs.get? .x1 = some c.stop ∧ ∀ r, volatile r = false → t.regs.get? r = s.regs.get? r

def Allowed (c : Call) (write : Bool) (a : Address) : Prop :=
  c.frame.Contains a ∨ c.outputRegion.Contains a ∨
    write = false ∧ (c.stateRegion.Contains a ∨ c.queryRegion.Contains a)

def WriteAllowed (c : Call) (p : Placement) (a : Address) : Prop :=
  ∃ base, c.writable base ∧ ∃ i < 8, a = p.physical base + BitVec.ofNat 64 i

def MemoryClaim : Prop := AcrossEntries fun c p s =>
  ∃ t, Run c s t ∧ RAMFrame p.ordinary s t ∧
    (∀ event ∈ trace c, ∀ write address width, event.data = some (write,address,width) →
      ∀ i < width, Allowed c write (address + BitVec.ofNat 64 i)) ∧
    ∀ a, ¬ WriteAllowed c p a → t.mem[a.toNat]? = s.mem[a.toNat]?

def TerminationClaim : Prop := AcrossEntries fun c _ s =>
  ∃ t, Run c s t ∧ t.regs.get? .PC = some c.stop ∧
    (∀ event ∈ trace c, event.pc ≠ c.stop) ∧ (∀ u, Run c s u → u = t)

def ConcurrencyClaim : Prop := AcrossEntries fun c p s =>
  ∀ slots : List (List Peer), slots.length = (trace c).length + 1 →
    (∀ w ∈ slots.flatten, PeerSafe c p w.1) →
    ∃ t, Run c s t ∧ t.mem = (finalState c p s).mem ∧
      let u := applyPeerWrites t slots.flatten
      Interleaves c (trace c) slots s u ∧ u.regs.get? .PC = some c.stop ∧
        u.regs.get? .x10 = some status

structure PublicSame (c d : Call) : Prop where
  base : c.base = d.base
  state : c.state = d.state
  query : c.query = d.query
  output : c.output = d.output
  stack : c.stack = d.stack
  enabled : c.input.enabled = 0 ↔ d.input.enabled = 0
  capability : c.input.enabled ≠ 0 →
    PartialFlags.negotiated c.input.capability = PartialFlags.negotiated d.input.capability ∧
    c.input.capabilityAddress = d.input.capabilityAddress
  subscription : c.input.enabled ≠ 0 → PartialFlags.negotiated c.input.capability = true →
    c.input.subscriptionAddress = d.input.subscriptionAddress
  topic : c.topicWord = d.topicWord

def PublicTraceClaim : Prop := ∀ c d p q s t, Entry c p s → Entry d q t → PublicSame c d →
  ∃ sf tf, Run c s sf ∧ Run d t tf ∧ trace c = trace d

def DisclosureClaim : Prop := AcrossEntries fun c p s =>
  ∃ t, Run c s t ∧ t.mem = (finalState c p s).mem ∧ t.regs.get? .x10 = some status ∧
    ∀ r, volatile r = false → t.regs.get? r = s.regs.get? r

def timingSafe : instruction → Bool
  | .LOAD (_, _, _, false, 8) | .STORE (_, _, _, 8) |
    .ITYPE (_, _, _, .ADDI) | .ITYPE (_, _, _, .ANDI) |
    .RTYPE (_, _, _, .ADD) | .RTYPE (_, _, _, .AND) |
    .SHIFTIOP (_, _, _, .SRLI) | .JAL (_, .Regidx 1) |
    .JALR (0, .Regidx 1, .Regidx 0) => true
  | _ => false

def TimingClaim : Prop := sites.all (fun s => timingSafe s.scalar) = true ∧
  PartialFlags.RISCV64.TimingClaim ∧ TopicAt.RISCV64.TimingClaim ∧
  AcrossEntries fun c _ s => ∃ t, Run c s t ∧ (trace c).length ≤ 64

def EffectsClaim : Prop := AcrossEntries fun c _ s =>
  ∃ t, Run c s t ∧ t.tags = s.tags ∧ t.sailOutput = s.sailOutput ∧
    t.cycleCount = s.cycleCount ∧ t.choiceState = s.choiceState

def requirements : Requirements where
  image := image.map (UInt8.ofNat ∘ BitVec.toNat)
  reference := ReferenceClaim
  abi := ABIClaim
  memorySafety := MemoryClaim
  termination := TerminationClaim
  concurrency := ConcurrencyClaim
  publicTrace := PublicTraceClaim
  disclosure := DisclosureClaim
  timing := TimingClaim
  effects := EffectsClaim

end Libp2p.WantsPartial.RISCV64
