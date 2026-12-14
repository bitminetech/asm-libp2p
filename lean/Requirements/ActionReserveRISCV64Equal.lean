import Reference.ActionReserve
import Models.ShellEventRISCV64Schedule
import Proofs.Baseline

namespace Libp2p.ActionReserve.RISCV64
open Libp2p.ShellEvent (Fits SameLayout newCount Target)
open Libp2p.ShellEvent.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.VarintLength.RISCV64 (patchWord)

def store (p : Placement) (s : Machine) (address value : Address) :=
  patchWord s (p.physical address) value

def expected (p : Placement) (s : Machine) (state : Address) (q : Request) :=
  appendRecord (store p) state q s

def Run (s final : Machine) (base state query stop : Address)
    (q : Request) : Prop :=
  FirstReturn base stop s (publicTrace base state query q) final

def OutputMatches (p : Placement) (s final : Machine) (state : Address) (q : Request) : Prop :=
  ∀ i < q.extent, (p.view final).byteAt (state + BitVec.ofNat 64 i) =
    (p.view (expected p s state q)).byteAt (state + BitVec.ofNat 64 i)

def ReferenceClaim : Prop := ∀ p s base state query stop q,
  Boundary p s base state query stop q →
  ∃ final, Run s final base state query stop q ∧
    final.regs.get? .x10 = some (status q) ∧
    final.mem = (expected p s state q).mem ∧
    (status q = 0 ↔ Fits q) ∧ (Fits q → q.offset + newCount q ≤ q.extent ∧ newCount q % 8 = 0)

def ABIClaim : Prop := ∀ p s base state query stop q,
  Boundary p s base state query stop q →
  ∃ final, Run s final base state query stop q ∧ final.regs.get? .PC = some stop ∧
    ∀ r, volatile r = false → final.regs.get? r = s.regs.get? r

def MemoryClaim : Prop := ∀ p s base state query stop q,
  Boundary p s base state query stop q →
  ∃ final, Run s final base state query stop q ∧
    (∀ byte : Address, (∀ i < q.extent, byte ≠ p.physical (state + BitVec.ofNat 64 i)) →
      final.mem[byte.toNat]? = s.mem[byte.toNat]?) ∧
    ∀ event ∈ publicTrace base state query q, ∀ a n, event.data = some (a,n) →
      (Borrowed state query a n ∧ (Span ⟨state, q.extent⟩ a n ∨ Span ⟨query,16⟩ a n)) ∨
      (Fits q ∧ Target state q a ∧ n = 8 ∧ Span ⟨state,q.extent⟩ a n)

def TerminationClaim : Prop := ∀ p s base state query stop q,
  Boundary p s base state query stop q →
  ∃ final, Run s final base state query stop q ∧
    (publicTrace base state query q).length ≤ 5 * q.words + 17 ∧
    (∀ other trace, FirstReturn base stop s trace other →
      other = final ∧ trace = publicTrace base state query q) ∧
    ∀ event ∈ publicTrace base state query q, event.pc ≠ stop

def ConcurrencyClaim : Prop := ∀ p s base state query stop q,
  Boundary p s base state query stop q →
  ∀ slots : List (List (Address × BitVec 8)),
  slots.length = (publicTrace base state query q).length + 1 →
  (∀ w ∈ slots.flatten, PeerSafe p base state query stop q w.1) →
  ∃ final, Interleaves base stop (PeerSafe p base state query stop q)
    s (publicTrace base state query q) final ∧ final.regs.get? .x10 = some (status q) ∧
    OutputMatches p s final state q

def PublicTraceClaim : Prop := ∀ p s t base state query stop q r,
  Boundary p s base state query stop q →
  Boundary p t base state query stop r → SameLayout q r →
  ∃ left right, Run s left base state query stop q ∧
    Run t right base state query stop r ∧
    ∀ a b, FirstReturn base stop s a left → FirstReturn base stop t b right → a = b

def DisclosureClaim : Prop := ∀ p s base state query stop q,
  Boundary p s base state query stop q →
  ∃ final, Run s final base state query stop q ∧ final.regs.get? .x10 = some (status q) ∧
    final.mem = (expected p s state q).mem

def timingSafe (instruction : instruction) : Bool :=
  match instruction with
  | .LOAD (_,_,_,false,8) | .STORE (_,_,_,8) | .BTYPE (_,_,_,.BLTU)
  | .RTYPE (_,_,_,.SUB) | .BTYPE (_,_,_,.BEQ) | .RTYPE (_,_,_,.ADD)
  | .ITYPE (_,_,_,.ADDI) | .JAL (_, .Regidx 0) | .JALR (0, .Regidx 1, .Regidx 0) => true
  | _ => false

def TimingClaim : Prop := sites.all (fun s => timingSafe s.scalar) = true ∧
  ∀ p s base state query stop q,
  Boundary p s base state query stop q →
  ∃ final, Run s final base state query stop q ∧
    (publicTrace base state query q).length ≤ 5 * q.words + 17

def EffectsClaim : Prop := ∀ p s base state query stop q,
  Boundary p s base state query stop q →
  ∃ final, Run s final base state query stop q ∧ Stable p s final ∧
    final.mem = (expected p s state q).mem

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

end Libp2p.ActionReserve.RISCV64
