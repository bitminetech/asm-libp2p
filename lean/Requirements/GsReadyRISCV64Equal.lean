import Models.GsReadyRISCV64Schedule
import Proofs.Baseline

namespace Libp2p.GsReady.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.VarintLength.RISCV64 (patchWord applyPeerWrites)

structure Entry (p : Placement) (s : Machine) (base input output stop : Address) : Prop where
  boundary : Boundary p s base input output stop
  loaded : ImageMapped (p.view s) base
  returnExecutable : p.executable stop
  pc : s.regs.get? .PC = some (sitePC base 0)
  inputArg : s.regs.get? .x10 = some input
  outputArg : s.regs.get? .x11 = some output
  stackAligned : ∃ sp : Address, s.regs.get? .x2 = some sp ∧ sp.toNat % 16 = 0
  link : s.regs.get? .x1 = some stop

abbrev AcrossEntries (claim : Placement → Machine → Address → Address → Address → Address → Prop) :=
  ∀ p s base input output stop, Entry p s base input output stop → claim p s base input output stop

def resultWord (p : Placement) (s : Machine) (input : Address) : Address :=
  result p s input

def referenceMemory (p : Placement) (s : Machine) (input output : Address) :=
  (patchWord s (p.physical output) (resultWord p s input)).mem

def Run (p : Placement) (s final : Machine) (base input output stop : Address) : Prop :=
  FirstReturn base stop s
    (publicTrace base input output (accessClass p s input)) final

def OutputMatches (p : Placement) (s final : Machine) (input output : Address) : Prop :=
  ∀ i < 8, (p.view final).byteAt (output + BitVec.ofNat 64 i) =
    ((resultWord p s input >>> (8 * i)).setWidth 8)

def ReferenceClaim : Prop := AcrossEntries fun p s base input output stop =>
  ∃ final, Run p s final base input output stop ∧
    final.regs.get? .x10 = some 0#64 ∧
    final.mem = referenceMemory p s input output ∧ OutputMatches p s final input output

def ABIClaim : Prop := AcrossEntries fun p s base input output stop =>
  ∃ final, Run p s final base input output stop ∧ final.regs.get? .PC = some stop ∧
    ∀ register, volatile register = false → final.regs.get? register = s.regs.get? register

def MemoryClaim : Prop := AcrossEntries fun p s base input output stop =>
  ∃ final, Run p s final base input output stop ∧
    (∀ physical, (∀ i < 8, physical ≠ p.physical output + BitVec.ofNat 64 i) →
      final.mem[physical.toNat]? = s.mem[physical.toNat]?) ∧
    RAMFrame p.ordinary s final ∧
    (⟨input, 88⟩ : Region).Valid ∧ (⟨output, 8⟩ : Region).Valid ∧
    ∀ event ∈ publicTrace base input output (accessClass p s input), ∀ addr, event.data = some addr →
      Borrowed input addr.1 addr.2 ∨ addr = (output, 8)

def TerminationClaim : Prop := AcrossEntries fun p s base input output stop =>
  ∃ final, Run p s final base input output stop ∧ final.regs.get? .PC = some stop ∧
    (publicTrace base input output (accessClass p s input)).length ∈ ([7, 10, 13] : List Nat) ∧
    ∀ other observations, FirstReturn base stop s observations other →
      other = final ∧ observations = publicTrace base input output (accessClass p s input)

def ConcurrencyClaim : Prop := AcrossEntries fun p s base input output stop =>
  ∀ slots : List (List (Address × BitVec 8)),
    slots.length = (publicTrace base input output (accessClass p s input)).length + 1 →
    (∀ w ∈ slots.flatten, PeerSafe p base input output stop w.1) →
    ∃ serial, Run p s serial base input output stop ∧
      let final := applyPeerWrites serial slots.flatten
      Interleaves base stop (PeerSafe p base input output stop) s
        (publicTrace base input output (accessClass p s input)) final ∧
      final.regs.get? .PC = some stop ∧ final.regs.get? .x10 = some 0#64 ∧
      OutputMatches p s final input output

def PublicTraceClaim : Prop := ∀ p q s t base input output stop,
  Entry p s base input output stop → Entry q t base input output stop →
  accessClass p s input = accessClass q t input →
  ∃ sf tf, Run p s sf base input output stop ∧ Run q t tf base input output stop ∧
    publicTrace base input output (accessClass p s input) = publicTrace base input output (accessClass q t input)

def DisclosureClaim : Prop := AcrossEntries fun p s base input output stop =>
  ∃ final, Run p s final base input output stop ∧
    final.regs.get? .x10 = some 0#64 ∧
    final.mem = referenceMemory p s input output ∧ Kept s final

/-- Architectural scalar timing assumes data-independent latency on the allowed
    operations. Instruction fetch and memory
    addresses are recorded in the public trace. -/
def timingSafe : instruction → Bool
  | .LOAD _ | .STORE _ => true
  | .RTYPE (_, _, _, .SLTU) => true
  | .ITYPE (_, _, _, .ANDI) | .ITYPE (_, _, _, .ADDI) | .JALR _ | .JAL _
  | .BTYPE (_, _, _, .BEQ) | .BTYPE (_, _, _, .BNE) => true
  | _ => false

def TimingClaim : Prop := sites.all (fun site => timingSafe site.scalar) = true ∧
  AcrossEntries fun p s base input output stop => ∃ final, Run p s final base input output stop ∧
    (publicTrace base input output (accessClass p s input)).length ∈ ([7, 10, 13] : List Nat)

def EffectsClaim : Prop := AcrossEntries fun p s base input output stop =>
  ∃ final, Run p s final base input output stop ∧ final.tags = s.tags ∧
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

end Libp2p.GsReady.RISCV64
