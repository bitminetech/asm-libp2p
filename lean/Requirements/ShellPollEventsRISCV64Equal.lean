import Models.ShellPollEventsRISCV64Schedule
import Proofs.Baseline

namespace Libp2p.ShellPollEvents.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.VarintLength.RISCV64 (patchWord applyPeerWrites)

structure Entry (p : Placement) (s : Machine) (base input array output stop : Address) : Prop where
  boundary : Boundary p s base input array output stop
  loaded : ImageMapped (p.view s) base
  returnExecutable : p.executable stop
  pc : s.regs.get? .PC = some (sitePC base 0)
  arrayArg : s.regs.get? .x11 = some array
  arg : s.regs.get? .x10 = some input
  out : s.regs.get? .x12 = some output
  link : s.regs.get? .x1 = some stop

abbrev AcrossEntries (claim : Placement → Machine → Address → Address → Address → Address → Address → Prop) :=
  ∀ p s base input array output stop, Entry p s base input array output stop → claim p s base input array output stop

def resultWord (p : Placement) (s : Machine) (input array : Address) : Address :=
  output (fieldWord p s input array)

def referenceMemory (p : Placement) (s : Machine) (input array output : Address) :=
  (patchWord s (p.physical output) (resultWord p s input array)).mem

def Run (p : Placement) (s final : Machine) (base input array output stop : Address) : Prop :=
  FirstReturn base stop s
    (publicTrace base input (fieldAddress p s input array) output) final

def OutputMatches (p : Placement) (s final : Machine) (input array output : Address) : Prop :=
  ∀ i < 8, (p.view final).byteAt (output + BitVec.ofNat 64 i) =
    ((resultWord p s input array >>> (8 * i)).setWidth 8)

def ReferenceClaim : Prop := AcrossEntries fun p s base input array output stop =>
  ∃ final, Run p s final base input array output stop ∧
    final.regs.get? .x10 = some 0#64 ∧
    final.mem = referenceMemory p s input array output ∧ OutputMatches p s final input array output ∧
    (resultWord p s input array).toNat < 2 ^ 16

def ABIClaim : Prop := AcrossEntries fun p s base input array output stop =>
  ∃ final, Run p s final base input array output stop ∧ final.regs.get? .PC = some stop ∧
    ∀ register, volatile register = false → final.regs.get? register = s.regs.get? register

def MemoryClaim : Prop := AcrossEntries fun p s base input array output stop =>
  ∃ final, Run p s final base input array output stop ∧
    (∀ physical, (∀ i < 8, physical ≠ p.physical output + BitVec.ofNat 64 i) →
      final.mem[physical.toNat]? = s.mem[physical.toNat]?) ∧
    RAMFrame p.ordinary s final ∧
    (fieldAddress p s input array).toNat = array.toNat + offset .posix (indexWord p s input).toNat ∧
    (fieldAddress p s input array).toNat % 2 = 0 ∧
    ∀ event ∈ publicTrace base input (fieldAddress p s input array) output, ∀ addr, event.data = some addr →
      Borrowed input (fieldAddress p s input array) addr.1 addr.2 ∨ addr = (output, 8)

def TerminationClaim : Prop := AcrossEntries fun p s base input array output stop =>
  ∃ final, Run p s final base input array output stop ∧ final.regs.get? .PC = some stop ∧
    (publicTrace base input (fieldAddress p s input array) output).length = 7 ∧
    ∀ other observations, FirstReturn base stop s observations other →
      other = final ∧ observations = publicTrace base input (fieldAddress p s input array) output

def ConcurrencyClaim : Prop := AcrossEntries fun p s base input array output stop =>
  ∀ slots : List (List (Address × BitVec 8)),
    slots.length = (publicTrace base input (fieldAddress p s input array) output).length + 1 →
    (∀ w ∈ slots.flatten, PeerSafe p base input (fieldAddress p s input array) output w.1) →
    ∃ serial, Run p s serial base input array output stop ∧
      let final := applyPeerWrites serial slots.flatten
      Interleaves base stop (PeerSafe p base input (fieldAddress p s input array) output) s
        (publicTrace base input (fieldAddress p s input array) output) final ∧
      final.regs.get? .PC = some stop ∧ final.regs.get? .x10 = some 0#64 ∧
      OutputMatches p s final input array output

def PublicTraceClaim : Prop := ∀ p q s t base input array output stop,
  Entry p s base input array output stop → Entry q t base input array output stop →
  indexWord p s input = indexWord q t input →
  ∃ sf tf, Run p s sf base input array output stop ∧ Run q t tf base input array output stop ∧
    publicTrace base input (fieldAddress p s input array) output = publicTrace base input (fieldAddress q t input array) output

def DisclosureClaim : Prop := AcrossEntries fun p s base input array output stop =>
  ∃ final, Run p s final base input array output stop ∧
    final.regs.get? .x10 = some 0#64 ∧
    final.mem = referenceMemory p s input array output ∧ Kept s final

/-- Architectural scalar timing assumes data-independent latency on the allowed
    operations. Instruction fetch and memory
    addresses are recorded in the public trace. -/
def timingSafe : instruction → Bool
  | .LOAD _ | .STORE _ | .RTYPE (_, _, _, .ADD) => true
  | .ITYPE (_, _, _, .ADDI) | .SHIFTIOP (_, _, _, .SLLI) | .JALR _ => true
  | _ => false

def TimingClaim : Prop := sites.all (fun site => timingSafe site.scalar) = true ∧
  AcrossEntries fun p s base input array output stop => ∃ final, Run p s final base input array output stop ∧
    (publicTrace base input (fieldAddress p s input array) output).length = 7

def EffectsClaim : Prop := AcrossEntries fun p s base input array output stop =>
  ∃ final, Run p s final base input array output stop ∧ final.tags = s.tags ∧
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

end Libp2p.ShellPollEvents.RISCV64
