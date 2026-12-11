import Models.ActionShrinkRISCV64Schedule
import Proofs.Baseline

namespace Libp2p.ActionShrink.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.VarintLength.RISCV64 (patchWord applyPeerWrites)

structure Entry (p : Placement) (s : Machine) (base input action count stop : Address) : Prop where
  boundary : Boundary p s base input action count stop
  loaded : ImageMapped (p.view s) base
  returnExecutable : p.executable stop
  pc : s.regs.get? .PC = some (sitePC base 0)
  inputArg : s.regs.get? .x10 = some input
  actionArg : s.regs.get? .x11 = some action
  countArg : s.regs.get? .x12 = some count
  stackAligned : ∃ sp : Address, s.regs.get? .x2 = some sp ∧ sp.toNat % 16 = 0
  link : s.regs.get? .x1 = some stop

abbrev AcrossEntries (claim : Placement → Machine → Address → Address → Address → Address → Address → Prop) :=
  ∀ p s base input action count stop, Entry p s base input action count stop → claim p s base input action count stop

def resultWord (p : Placement) (s : Machine) (input action count : Address) (half : Fin 2) : Address :=
  let found := reference (fields p s input action count)
  if half = 0 then found.size else found.count

def referenceMemory (p : Placement) (s : Machine) (input action count : Address) :=
  (patchWord (patchWord s (p.physical (action)) (resultWord p s input action count 0))
    (p.physical (count)) (resultWord p s input action count 1)).mem

def Run (_p : Placement) (s final : Machine) (base input action count stop : Address) : Prop :=
  FirstReturn base stop s
    (publicTrace base input action count) final

def OutputMatches (p : Placement) (s final : Machine) (input action count : Address) : Prop :=
  ∀ (half : Fin 2) i, i < 8 →
    (p.view final).byteAt (stateAddr action count half + BitVec.ofNat 64 i) =
    ((resultWord p s input action count half >>> (8 * i)).setWidth 8)

def ReferenceClaim : Prop := AcrossEntries fun p s base input action count stop =>
  ∃ final, Run p s final base input action count stop ∧
    final.regs.get? .x10 = some 0#64 ∧
    final.mem = referenceMemory p s input action count ∧ OutputMatches p s final input action count ∧
    ∀ prefixBytes capacity, ListLayout (fields p s input action count) prefixBytes capacity →
      LayoutAfter (fields p s input action count) prefixBytes capacity

def ABIClaim : Prop := AcrossEntries fun p s base input action count stop =>
  ∃ final, Run p s final base input action count stop ∧ final.regs.get? .PC = some stop ∧
    ∀ register, volatile register = false → final.regs.get? register = s.regs.get? register

def MemoryClaim : Prop := AcrossEntries fun p s base input action count stop =>
  ∃ final, Run p s final base input action count stop ∧
    (∀ physical, (∀ (half : Fin 2) i, i < 8 → physical ≠ p.physical (stateAddr action count half) + BitVec.ofNat 64 i) →
      final.mem[physical.toNat]? = s.mem[physical.toNat]?) ∧
    RAMFrame p.ordinary s final ∧
    (⟨input, 8⟩ : Region).Valid ∧ (⟨action, 8⟩ : Region).Valid ∧ (⟨count, 8⟩ : Region).Valid ∧
    ∀ event ∈ publicTrace base input action count, ∀ addr, event.data = some addr →
      Borrowed input action count addr.1 ∧ addr.2 = 8

def TerminationClaim : Prop := AcrossEntries fun p s base input action count stop =>
  ∃ final, Run p s final base input action count stop ∧ final.regs.get? .PC = some stop ∧
    (publicTrace base input action count).length = 9 ∧
    ∀ other observations, FirstReturn base stop s observations other →
      other = final ∧ observations = publicTrace base input action count

def ConcurrencyClaim : Prop := AcrossEntries fun p s base input action count stop =>
  ∀ slots : List (List (Address × BitVec 8)),
    slots.length = (publicTrace base input action count).length + 1 →
    (∀ w ∈ slots.flatten, PeerSafe p base input action count stop w.1) →
    ∃ serial, Run p s serial base input action count stop ∧
      let final := applyPeerWrites serial slots.flatten
      Interleaves base stop (PeerSafe p base input action count stop) s
        (publicTrace base input action count) final ∧
      final.regs.get? .PC = some stop ∧ final.regs.get? .x10 = some 0#64 ∧
      OutputMatches p s final input action count

def PublicTraceClaim : Prop := ∀ p q s t base input action count stop,
  Entry p s base input action count stop → Entry q t base input action count stop →
  ∃ sf tf, Run p s sf base input action count stop ∧ Run q t tf base input action count stop ∧
    publicTrace base input action count = publicTrace base input action count

def DisclosureClaim : Prop := AcrossEntries fun p s base input action count stop =>
  ∃ final, Run p s final base input action count stop ∧
    final.regs.get? .x10 = some 0#64 ∧
    final.mem = referenceMemory p s input action count ∧ Kept s final

/-- Architectural scalar timing assumes data-independent latency on the allowed
    operations. Instruction fetch and memory
    addresses are recorded in the public trace. -/
def timingSafe : instruction → Bool
  | .LOAD _ | .STORE _ | .RTYPE (_, _, _, .SUB) => true
  | .ITYPE (_, _, _, .ADDI) | .JALR _ => true
  | _ => false

def TimingClaim : Prop := sites.all (fun site => timingSafe site.scalar) = true ∧
  AcrossEntries fun p s base input action count stop => ∃ final, Run p s final base input action count stop ∧
    (publicTrace base input action count).length = 9

def EffectsClaim : Prop := AcrossEntries fun p s base input action count stop =>
  ∃ final, Run p s final base input action count stop ∧ final.tags = s.tags ∧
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

end Libp2p.ActionShrink.RISCV64
