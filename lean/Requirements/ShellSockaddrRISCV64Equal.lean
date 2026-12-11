import Models.ShellSockaddrRISCV64Schedule
import Proofs.Baseline

namespace Libp2p.ShellSockaddr.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.VarintLength.RISCV64 (applyPeerWrites)
open Libp2p.ShellRoom.RISCV64 (volatile Kept)

structure Entry (p : Placement) (s : Machine) (base input output length stop : Address) : Prop where
  boundary : Boundary p s base input output length stop
  loaded : ImageMapped (p.view s) base
  returnExecutable : p.executable stop

abbrev AcrossEntries (claim : Placement → Machine → Address → Address → Address → Address → Address → Prop) :=
  ∀ p s base input output length stop, Entry p s base input output length stop → claim p s base input output length stop

def Run (p : Placement) (s final : Machine) (base input output length stop : Address) : Prop :=
  FirstReturn base stop s (publicTrace base input output length (isIPv6 p s input)) final

def ReferenceClaim : Prop := AcrossEntries fun p s base input output length stop =>
  ∃ final, Run p s final base input output length stop ∧ final.regs.get? .x10 = some 0#64 ∧
    final.mem = (referenceState p s input output length).mem

def ABIClaim : Prop := AcrossEntries fun p s base input output length stop =>
  ∃ final, Run p s final base input output length stop ∧ final.regs.get? .PC = some stop ∧
    ∀ r, volatile r = false → final.regs.get? r = s.regs.get? r

def DataSpan (input output length : Address) (access : Address × Nat) : Prop :=
  Span ⟨input, 32⟩ access.1 access.2 ∨ Span ⟨output, 32⟩ access.1 access.2 ∨ Span ⟨length, 8⟩ access.1 access.2

def MemoryClaim : Prop := AcrossEntries fun p s base input output length stop =>
  ∃ final, Run p s final base input output length stop ∧
    (∀ a, ¬ Output p output length a → final.mem[a.toNat]? = s.mem[a.toNat]?) ∧ RAMFrame p.ordinary s final ∧
    ∀ event ∈ publicTrace base input output length (isIPv6 p s input), ∀ access,
      event.data = some access → DataSpan input output length access

def retiredCount (v6 : Bool) : Nat := if v6 then 24 else 22

def TerminationClaim : Prop := AcrossEntries fun p s base input output length stop =>
  ∃ final, Run p s final base input output length stop ∧ final.regs.get? .PC = some stop ∧
    (publicTrace base input output length (isIPv6 p s input)).length = retiredCount (isIPv6 p s input) ∧
    ∀ other observations, FirstReturn base stop s observations other →
      other = final ∧ observations = publicTrace base input output length (isIPv6 p s input)

def ConcurrencyClaim : Prop := AcrossEntries fun p s base input output length stop =>
  ∀ slots : List (List (Address × BitVec 8)),
    slots.length = (publicTrace base input output length (isIPv6 p s input)).length + 1 →
    (∀ w ∈ slots.flatten, PeerSafe p base input output length stop w.1) →
    ∃ serial, Run p s serial base input output length stop ∧
      let final := applyPeerWrites serial slots.flatten
      Interleaves base stop (PeerSafe p base input output length stop) s
        (publicTrace base input output length (isIPv6 p s input)) final ∧
      final.regs.get? .PC = some stop ∧ final.regs.get? .x10 = some 0#64 ∧
      ∀ a, Output p output length a → final.mem[a.toNat]? = (referenceState p s input output length).mem[a.toNat]?

def PublicTraceClaim : Prop := ∀ p q s t base input output length stop,
  Entry p s base input output length stop → Entry q t base input output length stop →
  isIPv6 p s input = isIPv6 q t input →
  ∃ sf tf, Run p s sf base input output length stop ∧ Run q t tf base input output length stop ∧
    publicTrace base input output length (isIPv6 p s input) = publicTrace base input output length (isIPv6 q t input)

def DisclosureClaim : Prop := AcrossEntries fun p s base input output length stop =>
  ∃ final, Run p s final base input output length stop ∧ final.regs.get? .x10 = some 0#64 ∧
    final.mem = (referenceState p s input output length).mem ∧ Kept s final

def timingSafe : instruction → Bool
  | .LOAD _ | .STORE _ | .RTYPE (_, _, _, .OR) => true
  | .ITYPE (_, _, _, .ADDI) | .ITYPE (_, _, _, .ANDI) => true
  | .SHIFTIOP (_, _, _, .SLLI) | .SHIFTIOP (_, _, _, .SRLI) => true
  | .BTYPE (_, _, _, .BEQ) | .JALR _ => true
  | _ => false

def TimingClaim : Prop := sites.all (fun site => timingSafe site.scalar) = true ∧
  AcrossEntries fun p s base input output length stop => ∃ final, Run p s final base input output length stop ∧
    (publicTrace base input output length (isIPv6 p s input)).length = retiredCount (isIPv6 p s input)

def EffectsClaim : Prop := AcrossEntries fun p s base input output length stop =>
  ∃ final, Run p s final base input output length stop ∧ final.tags = s.tags ∧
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

end Libp2p.ShellSockaddr.RISCV64
