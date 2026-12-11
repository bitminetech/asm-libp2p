import Models.ListOutboundRISCV64Schedule
import Proofs.Baseline

namespace Libp2p.ListOutbound.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.VarintLength.RISCV64 (patchWord applyPeerWrites)

structure Entry (c : Call) (p : Placement) (s : Machine) : Prop where
  boundary : Boundary c p s
  loaded : ImageMapped (p.view s) c.base
  returnExecutable : p.executable c.stop
  pc : s.regs.get? .PC = some (sitePC c.base 0)
  listArg : s.regs.get? .x10 = some c.list
  stateArg : s.regs.get? .x12 = some c.state
  indexArg : s.regs.get? .x11 = some c.input
  outputArg : s.regs.get? .x13 = some c.output
  stackAligned : ∃ sp : Address, s.regs.get? .x2 = some sp ∧ sp.toNat % 16 = 0
  link : s.regs.get? .x1 = some c.stop

abbrev AcrossEntries (claim : Call → Placement → Machine → Prop) :=
  ∀ c p s, Entry c p s → claim c p s

def trace (c : Call) (p : Placement) (s : Machine) : List Observation := path.map (expectedEvent c p s)

def referenceMemory (c : Call) (p : Placement) (s : Machine) :=
  (patchWord s (p.physical c.output) (c.result p s)).mem

def Run (c : Call) (p : Placement) (s final : Machine) : Prop :=
  FirstReturn c.base c.stop s (trace c p s) final

def OutputMatches (c : Call) (p : Placement) (s final : Machine) : Prop :=
  ∀ i < 8, (p.view final).byteAt (c.output + BitVec.ofNat 64 i) =
    ((c.result p s >>> (8 * i)).setWidth 8)

def ReferenceClaim : Prop := AcrossEntries fun c p s =>
  ∀ (list : List UInt32) (table : List (BitVec 64)),
    list[(c.index p s).toNat]? = some (UInt32.ofNat (c.peer p s).toNat) →
    table[(c.peer p s).toNat]? = some (word p s (c.flags p s)) →
    ∃ final, Run c p s final ∧ final.regs.get? .x10 = some 0#64 ∧
      final.mem = referenceMemory c p s ∧ OutputMatches c p s final ∧
      (lookup list table (c.index p s).toNat).map outcome = some (c.result p s)

def ABIClaim : Prop := AcrossEntries fun c p s =>
  ∃ final, Run c p s final ∧ final.regs.get? .PC = some c.stop ∧
    ∀ register, volatile register = false → final.regs.get? register = s.regs.get? register

def MemoryClaim : Prop := AcrossEntries fun c p s =>
  ∃ final, Run c p s final ∧
    (∀ physical, (∀ i < 8, physical ≠ p.physical c.output + BitVec.ofNat 64 i) →
      final.mem[physical.toNat]? = s.mem[physical.toNat]?) ∧
    RAMFrame p.ordinary s final ∧
    ∀ event ∈ trace c p s, ∀ addr, event.data = some addr →
      (Readable c p s addr.1 addr.2 ∨ (addr.1 = c.output ∧ addr.2 = 8)) ∧
        (Span ⟨c.input, 8⟩ addr.1 addr.2 ∨ Span ⟨c.list, c.listBytes⟩ addr.1 addr.2 ∨
          Span ⟨c.state, c.extent⟩ addr.1 addr.2 ∨ Span ⟨c.output, 8⟩ addr.1 addr.2)

def TerminationClaim : Prop := AcrossEntries fun c p s =>
  ∃ final, Run c p s final ∧ final.regs.get? .PC = some c.stop ∧
    ∀ other observations, FirstReturn c.base c.stop s observations other →
      other = final ∧ observations = trace c p s

def ConcurrencyClaim : Prop := AcrossEntries fun c p s =>
  ∀ slots : List (List (Address × BitVec 8)),
    slots.length = (trace c p s).length + 1 →
    (∀ w ∈ slots.flatten, PeerSafe c p s w.1) →
    ∃ serial, Run c p s serial ∧
      let final := applyPeerWrites serial slots.flatten
      Interleaves c.base c.stop (PeerSafe c p s) s (trace c p s) final ∧
      final.regs.get? .PC = some c.stop ∧ final.regs.get? .x10 = some 0#64 ∧
      OutputMatches c p s final

def PublicTraceClaim : Prop := ∀ c p q s t,
  Entry c p s → Entry c q t → c.listCell p s = c.listCell q t → c.flags p s = c.flags q t →
  ∃ sf tf, Run c p s sf ∧ Run c q t tf ∧ trace c p s = trace c q t

def DisclosureClaim : Prop := AcrossEntries fun c p s =>
  ∃ final, Run c p s final ∧ final.regs.get? .x10 = some 0#64 ∧
    final.mem = referenceMemory c p s ∧ Kept s final

/-- Scalar architectural timing accounts for retired instructions and public
fetch/load/store addresses. Physical operand latency is platform-dependent. -/
def timingSafe : instruction → Bool
  | .LOAD _ | .STORE _ | .ITYPE (_, _, _, .ADDI)
  | .RTYPE (_, _, _, .ADD) | .ITYPE (_, _, _, .ANDI)
  | .SHIFTIOP (_, _, _, .SLLI) | .SHIFTIOP (_, _, _, .SRLI) | .MUL _ | .JALR _ => true
  | _ => false

def TimingClaim : Prop := sites.all (fun site => timingSafe site.scalar) = true ∧
  AcrossEntries fun c p s => ∃ final, Run c p s final ∧
    (trace c p s).length = 14

def EffectsClaim : Prop := AcrossEntries fun c p s =>
  ∃ final, Run c p s final ∧ final.tags = s.tags ∧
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

end Libp2p.ListOutbound.RISCV64
