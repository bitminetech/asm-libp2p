import Models.DwRingRISCV64Schedule
import Proofs.Baseline

namespace Libp2p.DwRing.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.VarintLength.RISCV64 (patchWord applyPeerWrites)

structure Entry (c : Call) (p : Placement) (s : Machine) : Prop where
  boundary : Boundary c p s
  loaded : ImageMapped (p.view s) c.base
  returnExecutable : p.executable c.stop
  pc : s.regs.get? .PC = some (sitePC c.base 0)
  stateArg : s.regs.get? .x10 = some c.state
  indexArg : s.regs.get? .x11 = some c.input
  outputArg : s.regs.get? .x12 = some c.output
  stackAligned : ∃ sp : Address, s.regs.get? .x2 = some sp ∧ sp.toNat % 16 = 0
  link : s.regs.get? .x1 = some c.stop

abbrev AcrossEntries (claim : Call → Placement → Machine → Prop) :=
  ∀ c p s, Entry c p s → claim c p s

def trace (c : Call) : List Observation := path.map (expectedEvent c)

def referenceMemory (c : Call) (p : Placement) (s : Machine) :=
  (patchWord s (p.physical c.output) (c.result p s)).mem

def Run (c : Call) (s final : Machine) : Prop :=
  FirstReturn c.base c.stop s (trace c) final

def OutputMatches (c : Call) (p : Placement) (s final : Machine) : Prop :=
  ∀ i < 8, (p.view final).byteAt (c.output + BitVec.ofNat 64 i) =
    ((c.result p s >>> (8 * i)).setWidth 8)

def ReferenceClaim : Prop := AcrossEntries fun c p s =>
  ∃ final, Run c s final ∧ final.regs.get? .x10 = some 0#64 ∧
    final.mem = referenceMemory c p s ∧ OutputMatches c p s final ∧
    (c.result p s).toNat = ringOffset (c.start p s).toNat (c.count p s).toNat (c.peerIndex p s).toNat ∧
    (c.result p s).toNat + (c.count p s).toNat * recordSize ≤ c.extent ∧ (c.result p s).toNat % 8 = 0 ∧
    c.state.toNat + (c.result p s).toNat < 2^64

def ABIClaim : Prop := AcrossEntries fun c _ s =>
  ∃ final, Run c s final ∧ final.regs.get? .PC = some c.stop ∧
    ∀ register, volatile register = false → final.regs.get? register = s.regs.get? register

def MemoryClaim : Prop := AcrossEntries fun c p s =>
  ∃ final, Run c s final ∧
    (∀ physical, (∀ i < 8, physical ≠ p.physical c.output + BitVec.ofNat 64 i) →
      final.mem[physical.toNat]? = s.mem[physical.toNat]?) ∧
    RAMFrame p.ordinary s final ∧
    ∀ event ∈ trace c, ∀ addr, event.data = some addr →
      addr.2 = 8 ∧ (Readable c addr.1 ∨ addr.1 = c.output)

def TerminationClaim : Prop := AcrossEntries fun c _ s =>
  ∃ final, Run c s final ∧ final.regs.get? .PC = some c.stop ∧
    ∀ other observations, FirstReturn c.base c.stop s observations other →
      other = final ∧ observations = trace c

def ConcurrencyClaim : Prop := AcrossEntries fun c p s =>
  ∀ slots : List (List (Address × BitVec 8)),
    slots.length = (trace c).length + 1 →
    (∀ w ∈ slots.flatten, PeerSafe c p w.1) →
    ∃ serial, Run c s serial ∧
      let final := applyPeerWrites serial slots.flatten
      Interleaves c.base c.stop (PeerSafe c p) s (trace c) final ∧
      final.regs.get? .PC = some c.stop ∧ final.regs.get? .x10 = some 0#64 ∧
      OutputMatches c p s final

def PublicTraceClaim : Prop := ∀ c p q s t,
  Entry c p s → Entry c q t →
  ∃ sf tf, Run c s sf ∧ Run c t tf ∧ trace c = trace c

def DisclosureClaim : Prop := AcrossEntries fun c p s =>
  ∃ final, Run c s final ∧ final.regs.get? .x10 = some 0#64 ∧
    final.mem = referenceMemory c p s ∧ Kept s final

/-- Scalar architectural timing accounts for retired instructions and public
fetch/load/store addresses. Physical operand latency is platform-dependent. -/
def timingSafe : instruction → Bool
  | .LOAD _ | .STORE _ | .ITYPE (_, _, _, .ADDI)
  | .SHIFTIOP (4, _, _, .SLLI) | .RTYPE (_, _, _, .ADD) | .MUL _ | .JALR _ => true
  | _ => false

def TimingClaim : Prop := sites.all (fun site => timingSafe site.scalar) = true ∧
  AcrossEntries fun c _ s => ∃ final, Run c s final ∧
    (trace c).length = 11

def EffectsClaim : Prop := AcrossEntries fun c _ s =>
  ∃ final, Run c s final ∧ final.tags = s.tags ∧
    final.sailOutput = s.sailOutput ∧ final.cycleCount = s.cycleCount ∧ final.choiceState = s.choiceState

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

end Libp2p.DwRing.RISCV64
