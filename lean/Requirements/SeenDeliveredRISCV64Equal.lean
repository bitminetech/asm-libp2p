import Models.SeenDeliveredRISCV64Schedule
import Proofs.Baseline

namespace Libp2p.SeenDelivered.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.VarintLength.RISCV64 (patchWord applyPeerWrites)

structure EntryBoundary (p : Placement) (s : Machine) (base state query output stop : Address)
    (rows : List (BitVec 16)) : Prop where
  native : Boundary p s base state query output stop rows.length
  records : tableAt p s state 0 rows

def answer (p : Placement) (s : Machine) (query : Address) (rows : List (BitVec 16)) : Address :=
  membership (mappedBytes (p.view s) query 8) rows

def events (p : Placement) (s : Machine) (base state query output : Address)
    (rows : List (BitVec 16)) : List Observation :=
  publicTrace base state query output (mappedBytes (p.view s) query 8) rows

def Run (p : Placement) (s final : Machine) (base state query output stop : Address)
    (rows : List (BitVec 16)) : Prop :=
  FirstReturn base stop s (events p s base state query output rows) final

def OutputMatches (p : Placement) (final : Machine) (output word : Address) : Prop :=
  ∀ i < 8, (p.view final).byteAt (output + BitVec.ofNat 64 i) = (word >>> (8 * i)).setWidth 8

def ReferenceClaim : Prop := ∀ p s base state query output stop rows,
  EntryBoundary p s base state query output stop rows →
  ∃ final, Run p s final base state query output stop rows ∧
    final.regs.get? .x10 = some 0#64 ∧
    OutputMatches p final output (answer p s query rows)

def ABIClaim : Prop := ∀ p s base state query output stop rows,
  EntryBoundary p s base state query output stop rows →
  ∃ final, Run p s final base state query output stop rows ∧ final.regs.get? .PC = some stop ∧
    ∀ r, volatile r = false → final.regs.get? r = s.regs.get? r

def MemoryClaim : Prop := ∀ p s base state query output stop rows,
  EntryBoundary p s base state query output stop rows →
  ∃ final, Run p s final base state query output stop rows ∧
    (∀ byte, (∀ j < 8, byte ≠ p.physical output + BitVec.ofNat 64 j) →
      final.mem[byte.toNat]? = s.mem[byte.toNat]?) ∧
    ∀ event ∈ events p s base state query output rows, ∀ a n,
      event.data = some (a,n) →
      (Borrowed state query rows.length a n ∧ (Span ⟨state, 2 * capacity⟩ a n ∨ Span ⟨query,16⟩ a n)) ∨
        (a = output ∧ n = 8 ∧ Span ⟨output,8⟩ a n)

def TerminationClaim : Prop := ∀ p s base state query output stop rows,
  EntryBoundary p s base state query output stop rows →
  ∃ final, Run p s final base state query output stop rows ∧
    (events p s base state query output rows).length ≤ 6 * rows.length + 10 ∧
    (∀ other trace, FirstReturn base stop s trace other →
      other = final ∧ trace = events p s base state query output rows) ∧
    ∀ event ∈ events p s base state query output rows, event.pc ≠ stop

def ConcurrencyClaim : Prop := ∀ p s base state query output stop rows,
  EntryBoundary p s base state query output stop rows →
  ∀ slots : List (List (Address × BitVec 8)),
  slots.length = (events p s base state query output rows).length + 1 →
  (∀ w ∈ slots.flatten, PeerSafe p base state query output stop rows.length w.1) →
  ∃ final, Interleaves base stop (PeerSafe p base state query output stop rows.length)
    s (events p s base state query output rows) final ∧ final.regs.get? .x10 = some 0#64 ∧
    OutputMatches p final output (answer p s query rows)

def PublicTraceClaim : Prop := ∀ p s t base state query output stop rows,
  EntryBoundary p s base state query output stop rows →
  EntryBoundary p t base state query output stop rows →
  mappedBytes (p.view s) query 8 = mappedBytes (p.view t) query 8 →
  ∃ left right, Run p s left base state query output stop rows ∧
    Run p t right base state query output stop rows ∧
    events p s base state query output rows = events p t base state query output rows

def DisclosureClaim : Prop := ∀ p s base state query output stop rows,
  EntryBoundary p s base state query output stop rows →
  ∃ final, Run p s final base state query output stop rows ∧ final.regs.get? .x10 = some 0#64 ∧
    final.mem = (patchWord s (p.physical output) (answer p s query rows)).mem

def timingSafe (instruction : instruction) : Bool :=
  match instruction with
  | .LOAD (_,_,_,false,8) | .LOAD (_,_,_,true,2) | .STORE (_,_,_,8)
  | .BTYPE (_,_,_,.BEQ) | .BTYPE (_,_,_,.BNE) | .RTYPE (_,_,_,.ADD)
  | .ITYPE (_,_,_,.ADDI) | .JAL (_, .Regidx 0) | .JALR (0, .Regidx 1, .Regidx 0) => true
  | _ => false

def TimingClaim : Prop := sites.all (fun s => timingSafe s.scalar) = true ∧
  ∀ p s base state query output stop rows,
  EntryBoundary p s base state query output stop rows →
  ∃ final, Run p s final base state query output stop rows ∧
    (events p s base state query output rows).length ≤ 6 * rows.length + 10

def EffectsClaim : Prop := ∀ p s base state query output stop rows,
  EntryBoundary p s base state query output stop rows →
  ∃ final, Run p s final base state query output stop rows ∧ Stable p s final ∧
    final.mem = (patchWord s (p.physical output) (answer p s query rows)).mem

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

end Libp2p.SeenDelivered.RISCV64
