import Models.PartialFlagsRISCV64Schedule
import Proofs.Baseline

namespace Libp2p.PartialFlags.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.VarintLength.RISCV64 (patchWord applyPeerWrites)

def Run (s final : Machine) (base stop : Address) (data : CallData) : Prop :=
  FirstReturn base stop s (publicTrace base data) final

def OutputMatches (p : Placement) (final : Machine) (output word : Address) : Prop :=
  ∀ i < 8, (p.view final).byteAt (output + BitVec.ofNat 64 i) = (word >>> (8 * i)).setWidth 8

def ReferenceClaim : Prop := ∀ p s base state query output stop data,
  Boundary p s base state query output stop data →
  ∃ final, Run s final base stop data ∧
    final.regs.get? .x10 = some 0#64 ∧
    OutputMatches p final output data.snapshot.result

def ABIClaim : Prop := ∀ p s base state query output stop data,
  Boundary p s base state query output stop data →
  ∃ final, Run s final base stop data ∧ final.regs.get? .PC = some stop ∧
    ∀ r, volatile r = false → final.regs.get? r = s.regs.get? r

def MemoryClaim : Prop := ∀ p s base state query output stop data,
  Boundary p s base state query output stop data →
  ∃ final, Run s final base stop data ∧
    (∀ byte, (∀ j < 8, byte ≠ p.physical output + BitVec.ofNat 64 j) →
      final.mem[byte.toNat]? = s.mem[byte.toNat]?) ∧
    ∀ event ∈ publicTrace base data, ∀ a n,
      event.data = some (a,n) →
      (Borrowed state query data a n ∧ (Span ⟨state, data.bytes⟩ a n ∨ Span ⟨query,16⟩ a n)) ∨
        (a = output ∧ n = 8 ∧ Span ⟨output,8⟩ a n)

def TerminationClaim : Prop := ∀ p s base state query output stop data,
  Boundary p s base state query output stop data →
  ∃ final, Run s final base stop data ∧
    (publicTrace base data).length ≤ 26 ∧
    (∀ other trace, FirstReturn base stop s trace other →
      other = final ∧ trace = publicTrace base data) ∧
    ∀ event ∈ publicTrace base data, event.pc ≠ stop

def ConcurrencyClaim : Prop := ∀ p s base state query output stop data,
  Boundary p s base state query output stop data →
  ∀ slots : List (List (Address × BitVec 8)),
  slots.length = (publicTrace base data).length + 1 →
  (∀ w ∈ slots.flatten, PeerSafe p base state query output stop data w.1) →
  ∃ final, Interleaves base stop (PeerSafe p base state query output stop data)
    s (publicTrace base data) final ∧ final.regs.get? .x10 = some 0#64 ∧
    OutputMatches p final output data.snapshot.result

def PublicTraceClaim : Prop := ∀ p s t base state query output stop data other,
  Boundary p s base state query output stop data →
  Boundary p t base state query output stop other →
  data.snapshot.enabled = other.snapshot.enabled →
  negotiated data.snapshot.capability = negotiated other.snapshot.capability →
  data.snapshot.capabilityAddress = other.snapshot.capabilityAddress →
  data.snapshot.subscriptionAddress = other.snapshot.subscriptionAddress →
  ∃ left right, Run s left base stop data ∧
    Run t right base stop other ∧
    publicTrace base data = publicTrace base other

def DisclosureClaim : Prop := ∀ p s base state query output stop data,
  Boundary p s base state query output stop data →
  ∃ final, Run s final base stop data ∧ final.regs.get? .x10 = some 0#64 ∧
    final.mem = (patchWord s (p.physical output) data.snapshot.result).mem

def timingSafe (instruction : instruction) : Bool :=
  match instruction with
  | .LOAD (_,_,_,false,8) | .STORE (_,_,_,8)
  | .BTYPE (_,_,_,.BEQ) | .BTYPE (_,_,_,.BNE) | .RTYPE (_,_,_,.ADD)
  | .ITYPE (_,_,_,.ADDI) | .ITYPE (_,_,_,.ANDI) | .MUL _
  | .SHIFTIOP (6,_,_,.SLLI) | .SHIFTIOP (3,_,_,.SRLI) | .JAL (_, .Regidx 0) | .JALR (0, .Regidx 1, .Regidx 0) => true
  | _ => false

def TimingClaim : Prop := sites.all (fun s => timingSafe s.scalar) = true ∧
  ∀ p s base state query output stop data,
  Boundary p s base state query output stop data →
  ∃ final, Run s final base stop data ∧
    (publicTrace base data).length ≤ 26

def EffectsClaim : Prop := ∀ p s base state query output stop data,
  Boundary p s base state query output stop data →
  ∃ final, Run s final base stop data ∧ Stable p s final ∧
    final.mem = (patchWord s (p.physical output) data.snapshot.result).mem

def requirements : Discv5.Baseline.Requirements where
  image := image.map UInt8.ofBitVec
  reference := ReferenceClaim
  abi := ABIClaim
  memorySafety := MemoryClaim
  termination := TerminationClaim
  concurrency := ConcurrencyClaim
  publicTrace := PublicTraceClaim
  disclosure := DisclosureClaim
  timing := TimingClaim
  effects := EffectsClaim

end Libp2p.PartialFlags.RISCV64
