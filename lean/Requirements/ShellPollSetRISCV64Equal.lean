import Models.ShellPollSetRISCV64Schedule
import Proofs.Baseline

namespace Libp2p.ShellPollSet.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.VarintLength.RISCV64 (patchWord applyPeerWrites)

structure Entry (p : Placement) (s : Machine) (base socket events index array stop : Address) : Prop where
  boundary : Boundary p s base socket events index array stop
  loaded : ImageMapped (p.view s) base
  returnExecutable : p.executable stop
  pc : s.regs.get? .PC = some (sitePC base 0)
  arrayArg : s.regs.get? .x13 = some array
  socketArg : s.regs.get? .x10 = some socket
  eventsArg : s.regs.get? .x11 = some events
  indexArg : s.regs.get? .x12 = some index
  stackAligned : ∃ sp : Address, s.regs.get? .x2 = some sp ∧ sp.toNat % 16 = 0
  link : s.regs.get? .x1 = some stop

abbrev AcrossEntries (claim : Placement → Machine → Address → Address → Address → Address → Address → Address → Prop) :=
  ∀ p s base socket events index array stop, Entry p s base socket events index array stop → claim p s base socket events index array stop

def resultWord (p : Placement) (s : Machine) (socket events : Address) : Address :=
  packed (socketWord p s socket) (eventWord p s events)

def referenceMemory (p : Placement) (s : Machine) (socket events index array : Address) :=
  (patchWord s (p.physical (record p s index array)) (resultWord p s socket events)).mem

def Run (p : Placement) (s final : Machine) (base socket events index array stop : Address) : Prop :=
  FirstReturn base stop s
    (publicTrace base socket events index (record p s index array)) final

def OutputMatches (p : Placement) (s final : Machine) (socket events index array : Address) : Prop :=
  ∀ i < 8, (p.view final).byteAt (record p s index array + BitVec.ofNat 64 i) =
    ((resultWord p s socket events >>> (8 * i)).setWidth 8)

def ReferenceClaim : Prop := AcrossEntries fun p s base socket events index array stop =>
  ∃ final, Run p s final base socket events index array stop ∧
    final.regs.get? .x10 = some 0#64 ∧
    final.mem = referenceMemory p s socket events index array ∧ OutputMatches p s final socket events index array

def ABIClaim : Prop := AcrossEntries fun p s base socket events index array stop =>
  ∃ final, Run p s final base socket events index array stop ∧ final.regs.get? .PC = some stop ∧
    ∀ register, volatile register = false → final.regs.get? register = s.regs.get? register

def MemoryClaim : Prop := AcrossEntries fun p s base socket events index array stop =>
  ∃ final, Run p s final base socket events index array stop ∧
    (∀ physical, (∀ i < 8, physical ≠ p.physical (record p s index array) + BitVec.ofNat 64 i) →
      final.mem[physical.toNat]? = s.mem[physical.toNat]?) ∧
    RAMFrame p.ordinary s final ∧
    (∃ count, (indexWord p s index).toNat < count ∧
      (record p s index array).toNat = array.toNat + (indexWord p s index).toNat * 8 ∧
      (record p s index array).toNat + 8 ≤ array.toNat + count * 8 ∧
      array.toNat + count * 8 ≤ 2 ^ 64 ∧ (record p s index array).toNat % 8 = 0) ∧
    ∀ event ∈ publicTrace base socket events index (record p s index array), ∀ addr, event.data = some addr →
      Borrowed socket events index addr.1 addr.2 ∨ addr = (record p s index array, 8)

def TerminationClaim : Prop := AcrossEntries fun p s base socket events index array stop =>
  ∃ final, Run p s final base socket events index array stop ∧ final.regs.get? .PC = some stop ∧
    (publicTrace base socket events index (record p s index array)).length = 10 ∧
    ∀ other observations, FirstReturn base stop s observations other →
      other = final ∧ observations = publicTrace base socket events index (record p s index array)

def ConcurrencyClaim : Prop := AcrossEntries fun p s base socket events index array stop =>
  ∀ slots : List (List (Address × BitVec 8)),
    slots.length = (publicTrace base socket events index (record p s index array)).length + 1 →
    (∀ w ∈ slots.flatten, PeerSafe p base socket events index (record p s index array) w.1) →
    ∃ serial, Run p s serial base socket events index array stop ∧
      let final := applyPeerWrites serial slots.flatten
      Interleaves base stop (PeerSafe p base socket events index (record p s index array)) s
        (publicTrace base socket events index (record p s index array)) final ∧
      final.regs.get? .PC = some stop ∧ final.regs.get? .x10 = some 0#64 ∧
      OutputMatches p s final socket events index array

def PublicTraceClaim : Prop := ∀ p q s t base socket events index array stop,
  Entry p s base socket events index array stop → Entry q t base socket events index array stop →
  indexWord p s index = indexWord q t index →
  ∃ sf tf, Run p s sf base socket events index array stop ∧ Run q t tf base socket events index array stop ∧
    publicTrace base socket events index (record p s index array) = publicTrace base socket events index (record q t index array)

def DisclosureClaim : Prop := AcrossEntries fun p s base socket events index array stop =>
  ∃ final, Run p s final base socket events index array stop ∧
    final.regs.get? .x10 = some 0#64 ∧
    final.mem = referenceMemory p s socket events index array ∧ Kept s final

/-- Architectural scalar timing assumes data-independent latency on the allowed
    operations. Instruction fetch and memory
    addresses are recorded in the public trace. -/
def timingSafe : instruction → Bool
  | .LOAD _ | .STORE _ | .RTYPE (_, _, _, .ADD) | .RTYPE (_, _, _, .OR) => true
  | .ITYPE (_, _, _, .ADDI) | .SHIFTIOP (_, _, _, .SLLI) | .JALR _ => true
  | _ => false

def TimingClaim : Prop := sites.all (fun site => timingSafe site.scalar) = true ∧
  AcrossEntries fun p s base socket events index array stop => ∃ final, Run p s final base socket events index array stop ∧
    (publicTrace base socket events index (record p s index array)).length = 10

def EffectsClaim : Prop := AcrossEntries fun p s base socket events index array stop =>
  ∃ final, Run p s final base socket events index array stop ∧ final.tags = s.tags ∧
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

end Libp2p.ShellPollSet.RISCV64
