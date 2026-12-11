import Models.ShellAddressRISCV64Schedule
import Proofs.Baseline

namespace Libp2p.ShellAddress.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.VarintLength.RISCV64 (applyPeerWrites)


structure Entry (p : Placement) (s : Machine) (base input output length stop : Address) : Prop where
  boundary : Boundary p s base input output length stop
  loaded : ImageMapped (p.view s) base
  returnExecutable : p.executable stop

abbrev AcrossEntries (claim : Placement → Machine → Address → Address → Address → Address → Address → Prop) :=
  ∀ p s base input output length stop, Entry p s base input output length stop → claim p s base input output length stop

def Run (p : Placement) (s final : Machine) (base input output length stop : Address) : Prop :=
  FirstReturn base stop s (publicTrace base input output length (classify .linux (value p s input length))) final

def ReferenceClaim : Prop := AcrossEntries fun p s base input output length stop =>
  ∃ final, Run p s final base input output length stop ∧ final.regs.get? .x10 = some (status (reference .linux (value p s input length))) ∧
    final.mem = (referenceState p s input output length).mem

def ABIClaim : Prop := AcrossEntries fun p s base input output length stop =>
  ∃ final, Run p s final base input output length stop ∧ final.regs.get? .PC = some stop ∧
    ∀ r, volatile r = false → final.regs.get? r = s.regs.get? r

def DataSpan (extent : Nat) (input output length : Address) (access : Address × Nat) : Prop :=
  Span ⟨input, extent⟩ access.1 access.2 ∨ Span ⟨output, 32⟩ access.1 access.2 ∨ Span ⟨length, 4⟩ access.1 access.2

def MemoryClaim : Prop := AcrossEntries fun p s base input output length stop =>
  ∃ final, Run p s final base input output length stop ∧
    (∀ a, ¬ Output p output a → final.mem[a.toNat]? = s.mem[a.toNat]?) ∧ RAMFrame p.ordinary s final ∧
    ∀ event ∈ publicTrace base input output length (classify .linux (value p s input length)), ∀ access,
      event.data = some access → DataSpan (nativeExtent p s length) input output length access

def retiredCount : PathKind → Nat
  | .invalidExtent => 7
  | .invalidIPv4 => 8
  | .invalidIPv6 => 10
  | .ipv4 => 22
  | .ipv6Nonzero => 24
  | .ipv6Other => 29
  | .mapped => 33

def TerminationClaim : Prop := AcrossEntries fun p s base input output length stop =>
  ∃ final, Run p s final base input output length stop ∧ final.regs.get? .PC = some stop ∧
    (publicTrace base input output length (classify .linux (value p s input length))).length = retiredCount (classify .linux (value p s input length)) ∧
    ∀ other observations, FirstReturn base stop s observations other →
      other = final ∧ observations = publicTrace base input output length (classify .linux (value p s input length))

def ConcurrencyClaim : Prop := AcrossEntries fun p s base input output length stop =>
  ∀ slots : List (List (Address × BitVec 8)),
    slots.length = (publicTrace base input output length (classify .linux (value p s input length))).length + 1 →
    (∀ w ∈ slots.flatten, PeerSafe p s base input output length stop w.1) →
    ∃ serial, Run p s serial base input output length stop ∧
      let final := applyPeerWrites serial slots.flatten
      Interleaves base stop (PeerSafe p s base input output length stop) s
        (publicTrace base input output length (classify .linux (value p s input length))) final ∧
      final.regs.get? .PC = some stop ∧ final.regs.get? .x10 = some (status (reference .linux (value p s input length))) ∧
      ∀ a, Output p output a → final.mem[a.toNat]? = (referenceState p s input output length).mem[a.toNat]?

def PublicTraceClaim : Prop := ∀ p q s t base input output length stop,
  Entry p s base input output length stop → Entry q t base input output length stop →
  classify .linux (value p s input length) = classify .linux (value q t input length) →
  ∃ sf tf, Run p s sf base input output length stop ∧ Run q t tf base input output length stop ∧
    publicTrace base input output length (classify .linux (value p s input length)) = publicTrace base input output length (classify .linux (value q t input length))

def DisclosureClaim : Prop := AcrossEntries fun p s base input output length stop =>
  ∃ final, Run p s final base input output length stop ∧ final.regs.get? .x10 = some (status (reference .linux (value p s input length))) ∧
    final.mem = (referenceState p s input output length).mem ∧ Kept s final

def timingSafe : instruction → Bool
  | .LOAD _ | .STORE _ | .RTYPE (_, _, _, .OR) => true
  | .ITYPE (_, _, _, .ADDI) | .ITYPE (_, _, _, .ANDI) => true
  | .SHIFTIOP (_, _, _, .SLLI) | .SHIFTIOP (_, _, _, .SRLI) => true
  | .BTYPE (_, _, _, .BEQ) | .BTYPE (_, _, _, .BNE) | .JAL _ | .JALR _ | .UTYPE (_, _, .LUI) => true
  | _ => false

def TimingClaim : Prop := sites.all (fun site => timingSafe site.scalar) = true ∧
  AcrossEntries fun p s base input output length stop => ∃ final, Run p s final base input output length stop ∧
    (publicTrace base input output length (classify .linux (value p s input length))).length = retiredCount (classify .linux (value p s input length))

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

end Libp2p.ShellAddress.RISCV64
