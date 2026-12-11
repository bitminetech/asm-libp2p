import Models.RoomRISCV64Schedule
import Proofs.Baseline

namespace Libp2p.Room.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.VarintLength.RISCV64 (patchWord applyPeerWrites)

structure Entry (p : Placement) (s : Machine) (base input reserve output stop : Address) : Prop where
  boundary : Boundary p s base input reserve output stop
  loaded : ImageMapped (p.view s) base
  returnExecutable : p.executable stop
  pc : s.regs.get? .PC = some (sitePC base 0)
  inputArg : s.regs.get? .x10 = some input
  reserveArg : s.regs.get? .x11 = some reserve
  outputArg : s.regs.get? .x12 = some output
  stackAligned : ∃ sp : Address, s.regs.get? .x2 = some sp ∧ sp.toNat % 16 = 0
  link : s.regs.get? .x1 = some stop

abbrev AcrossEntries (claim : Placement → Machine → Address → Address → Address → Address → Address → Prop) :=
  ∀ p s base input reserve output stop, Entry p s base input reserve output stop → claim p s base input reserve output stop

def resultWord (p : Placement) (s : Machine) (input reserve : Address) : Address :=
  reference (sizing p s input reserve)

def referenceMemory (p : Placement) (s : Machine) (input reserve output : Address) :=
  (patchWord s (p.physical output) (resultWord p s input reserve)).mem

def Run (_p : Placement) (s final : Machine) (base input reserve output stop : Address) : Prop :=
  FirstReturn base stop s
    (publicTrace base input reserve output) final

def OutputMatches (p : Placement) (s final : Machine) (input reserve output : Address) : Prop :=
  ∀ i < 8, (p.view final).byteAt (output + BitVec.ofNat 64 i) =
    ((resultWord p s input reserve >>> (8 * i)).setWidth 8)

def ReferenceClaim : Prop := AcrossEntries fun p s base input reserve output stop =>
  ∃ final, Run p s final base input reserve output stop ∧
    final.regs.get? .x10 = some 0#64 ∧
    final.mem = referenceMemory p s input reserve output ∧ OutputMatches p s final input reserve output

def ABIClaim : Prop := AcrossEntries fun p s base input reserve output stop =>
  ∃ final, Run p s final base input reserve output stop ∧ final.regs.get? .PC = some stop ∧
    ∀ register, volatile register = false → final.regs.get? register = s.regs.get? register

def MemoryClaim : Prop := AcrossEntries fun p s base input reserve output stop =>
  ∃ final, Run p s final base input reserve output stop ∧
    (∀ physical, (∀ i < 8, physical ≠ p.physical output + BitVec.ofNat 64 i) →
      final.mem[physical.toNat]? = s.mem[physical.toNat]?) ∧
    RAMFrame p.ordinary s final ∧
    (⟨input, 24⟩ : Region).Valid ∧ (⟨reserve, 8⟩ : Region).Valid ∧ (⟨output, 8⟩ : Region).Valid ∧
    ∀ event ∈ publicTrace base input reserve output, ∀ addr, event.data = some addr →
      (Borrowed input reserve addr.1 ∧ addr.2 = 8) ∨ addr = (output, 8)

def TerminationClaim : Prop := AcrossEntries fun p s base input reserve output stop =>
  ∃ final, Run p s final base input reserve output stop ∧ final.regs.get? .PC = some stop ∧
    (publicTrace base input reserve output).length = 16 ∧
    ∀ other observations, FirstReturn base stop s observations other →
      other = final ∧ observations = publicTrace base input reserve output

def ConcurrencyClaim : Prop := AcrossEntries fun p s base input reserve output stop =>
  ∀ slots : List (List (Address × BitVec 8)),
    slots.length = (publicTrace base input reserve output).length + 1 →
    (∀ w ∈ slots.flatten, PeerSafe p base input reserve output stop w.1) →
    ∃ serial, Run p s serial base input reserve output stop ∧
      let final := applyPeerWrites serial slots.flatten
      Interleaves base stop (PeerSafe p base input reserve output stop) s
        (publicTrace base input reserve output) final ∧
      final.regs.get? .PC = some stop ∧ final.regs.get? .x10 = some 0#64 ∧
      OutputMatches p s final input reserve output

def PublicTraceClaim : Prop := ∀ p q s t base input reserve output stop,
  Entry p s base input reserve output stop → Entry q t base input reserve output stop →
  ∃ sf tf, Run p s sf base input reserve output stop ∧ Run q t tf base input reserve output stop ∧
    publicTrace base input reserve output = publicTrace base input reserve output

def DisclosureClaim : Prop := AcrossEntries fun p s base input reserve output stop =>
  ∃ final, Run p s final base input reserve output stop ∧
    final.regs.get? .x10 = some 0#64 ∧
    final.mem = referenceMemory p s input reserve output ∧ Kept s final

/-- Architectural scalar timing assumes data-independent latency on the allowed
    operations. Instruction fetch and memory
    addresses are recorded in the public trace. -/
def timingSafe : instruction → Bool
  | .LOAD _ | .STORE _ | .RTYPE (_, _, _, .SLTU) | .RTYPE (_, _, _, .SUB) => true
  | .RTYPE (_, _, _, .OR) | .RTYPE (_, _, _, .AND) => true
  | .ITYPE (_, _, _, .ADDI) | .ITYPE (_, _, _, .SLTIU) | .JALR _ => true
  | _ => false

def TimingClaim : Prop := sites.all (fun site => timingSafe site.scalar) = true ∧
  AcrossEntries fun p s base input reserve output stop => ∃ final, Run p s final base input reserve output stop ∧
    (publicTrace base input reserve output).length = 16

def EffectsClaim : Prop := AcrossEntries fun p s base input reserve output stop =>
  ∃ final, Run p s final base input reserve output stop ∧ final.tags = s.tags ∧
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

end Libp2p.Room.RISCV64
