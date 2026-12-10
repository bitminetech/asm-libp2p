import Models.ShellEntryRISCV64Schedule
import Proofs.Baseline

namespace Libp2p.ShellEntry.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.VarintLength.RISCV64 (patchWord applyPeerWrites)

structure Entry (p : Placement) (s : Machine) (base context input output stop : Address) : Prop where
  boundary : Boundary p s base context input output stop
  loaded : ImageMapped (p.view s) base
  returnExecutable : p.executable stop
  pc : s.regs.get? .PC = some (sitePC base 0)
  contextArg : s.regs.get? .x10 = some context
  arg : s.regs.get? .x11 = some input
  out : s.regs.get? .x12 = some output
  link : s.regs.get? .x1 = some stop

abbrev AcrossEntries (claim : Placement → Machine → Address → Address → Address → Address → Address → Prop) :=
  ∀ p s base context input output stop, Entry p s base context input output stop → claim p s base context input output stop

def resultWord (p : Placement) (s : Machine) (context input : Address) : Address :=
  (reference (callParams p s context) (readHandle p s input)).2

def referenceMemory (p : Placement) (s : Machine) (context input output : Address) :=
  (patchWord s (p.physical output) (resultWord p s context input)).mem

def Run (p : Placement) (s final : Machine) (base context input output stop : Address) : Prop :=
  FirstReturn base stop s
    (publicTrace base context input output (callParams p s context) (readHandle p s input)) final

def OutputMatches (p : Placement) (s final : Machine) (context input output : Address) : Prop :=
  ∀ i < 8, (p.view final).byteAt (output + BitVec.ofNat 64 i) =
    ((resultWord p s context input >>> (8 * i)).setWidth 8)

def ReferenceClaim : Prop := AcrossEntries fun p s base context input output stop =>
  ∃ final, Run p s final base context input output stop ∧
    final.regs.get? .x10 = some 0#64 ∧
    final.mem = referenceMemory p s context input output ∧ OutputMatches p s final context input output

def ABIClaim : Prop := AcrossEntries fun p s base context input output stop =>
  ∃ final, Run p s final base context input output stop ∧ final.regs.get? .PC = some stop ∧
    ∀ register, volatile register = false → final.regs.get? register = s.regs.get? register

def MemoryClaim : Prop := AcrossEntries fun p s base context input output stop =>
  ∃ final, Run p s final base context input output stop ∧
    (∀ physical, (∀ i < 8, physical ≠ p.physical output + BitVec.ofNat 64 i) →
      final.mem[physical.toNat]? = s.mem[physical.toNat]?) ∧
    RAMFrame p.ordinary s final ∧
    ∀ event ∈ publicTrace base context input output (callParams p s context) (readHandle p s input), ∀ addr, event.data = some addr →
      InputWord context input addr ∨ addr = output

def TerminationClaim : Prop := AcrossEntries fun p s base context input output stop =>
  ∃ final, Run p s final base context input output stop ∧ final.regs.get? .PC = some stop ∧
    (publicTrace base context input output (callParams p s context) (readHandle p s input)).length ≤ 13 ∧
    ∀ other observations, FirstReturn base stop s observations other →
      other = final ∧ observations = publicTrace base context input output (callParams p s context) (readHandle p s input)

def ConcurrencyClaim : Prop := AcrossEntries fun p s base context input output stop =>
  ∀ slots : List (List (Address × BitVec 8)),
    slots.length = (publicTrace base context input output (callParams p s context) (readHandle p s input)).length + 1 →
    (∀ w ∈ slots.flatten, PeerSafe p base context input output w.1) →
    ∃ serial, Run p s serial base context input output stop ∧
      let final := applyPeerWrites serial slots.flatten
      Interleaves base stop (PeerSafe p base context input output) s
        (publicTrace base context input output (callParams p s context) (readHandle p s input)) final ∧
      final.regs.get? .PC = some stop ∧ final.regs.get? .x10 = some 0#64 ∧
      OutputMatches p s final context input output

def PublicTraceClaim : Prop := ∀ p q s t base context input output stop,
  Entry p s base context input output stop → Entry q t base context input output stop →
  (callParams p s context).capacity = (callParams q t context).capacity →
  index (readHandle p s input) = index (readHandle q t input) →
  ∃ sf tf, Run p s sf base context input output stop ∧ Run q t tf base context input output stop ∧
    publicTrace base context input output (callParams p s context) (readHandle p s input) = publicTrace base context input output (callParams q t context) (readHandle q t input)

def DisclosureClaim : Prop := AcrossEntries fun p s base context input output stop =>
  ∃ final, Run p s final base context input output stop ∧
    final.regs.get? .x10 = some 0#64 ∧
    final.mem = referenceMemory p s context input output ∧ Kept s final

/-- Architectural scalar timing assumes data-independent latency on the allowed
    operations, including integer multiplication. Branch choices and memory
    addresses are recorded in the public trace. -/
def timingSafe : instruction → Bool
  | .LOAD _ | .STORE _ | .RTYPE (_, _, _, .ADD) | .MUL _ => true
  | .ITYPE (_, _, _, .ADDI) | .SHIFTIOP (_, _, _, .SLLI) | .SHIFTIOP (_, _, _, .SRLI) | .JALR _ => true
  | .BTYPE (_, _, _, .BGEU) => true
  | _ => false

def TimingClaim : Prop := sites.all (fun site => timingSafe site.scalar) = true ∧
  AcrossEntries fun p s base context input output stop => ∃ final, Run p s final base context input output stop ∧
    (publicTrace base context input output (callParams p s context) (readHandle p s input)).length ≤ 13

def EffectsClaim : Prop := AcrossEntries fun p s base context input output stop =>
  ∃ final, Run p s final base context input output stop ∧ final.tags = s.tags ∧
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

end Libp2p.ShellEntry.RISCV64
