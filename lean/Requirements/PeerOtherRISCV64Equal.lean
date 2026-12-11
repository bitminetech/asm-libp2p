import Models.PeerOtherRISCV64Schedule
import Proofs.Baseline

namespace Libp2p.PeerOther.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.VarintLength.RISCV64 (patchWord applyPeerWrites)

structure EntryBoundary (p : Placement) (s : Machine) (base state query output stop : Address)
    (extent table excluded : Nat) (rows : List Entry) : Prop where
  native : Boundary p s base state query output stop extent table rows.length
  records : TableFrom p s state table 0 rows
  excludedSlot : ∃ index : Fin rows.length, excluded = table + index.val * stride ∧
    mappedBytes (p.view s) (query + 8#64) 8 = BitVec.ofNat 64 excluded

def answer (p : Placement) (s : Machine) (query : Address) (table excluded : Nat) (rows : List Entry) : Address :=
  BitVec.ofNat 64 (reference (mappedBytes (p.view s) query 8) excluded table rows)

def events (p : Placement) (s : Machine) (base state query output : Address)
    (table excluded : Nat) (rows : List Entry) : List Observation :=
  publicTrace base state query output (mappedBytes (p.view s) query 8) excluded table rows

def Run (p : Placement) (s final : Machine) (base state query output stop : Address)
    (table excluded : Nat) (rows : List Entry) : Prop :=
  FirstReturn base stop s (events p s base state query output table excluded rows) final

def OutputMatches (p : Placement) (final : Machine) (output word : Address) : Prop :=
  ∀ i < 8, (p.view final).byteAt (output + BitVec.ofNat 64 i) = (word >>> (8 * i)).setWidth 8

def ReferenceClaim : Prop := ∀ p s base state query output stop extent table excluded rows,
  EntryBoundary p s base state query output stop extent table excluded rows →
  ∃ final, Run p s final base state query output stop table excluded rows ∧
    final.regs.get? .x10 = some 0#64 ∧
    OutputMatches p final output (answer p s query table excluded rows)

def ABIClaim : Prop := ∀ p s base state query output stop extent table excluded rows,
  EntryBoundary p s base state query output stop extent table excluded rows →
  ∃ final, Run p s final base state query output stop table excluded rows ∧ final.regs.get? .PC = some stop ∧
    ∀ r, volatile r = false → final.regs.get? r = s.regs.get? r

def MemoryClaim : Prop := ∀ p s base state query output stop extent table excluded rows,
  EntryBoundary p s base state query output stop extent table excluded rows →
  ∃ final, Run p s final base state query output stop table excluded rows ∧
    (∀ byte, (∀ j < 8, byte ≠ p.physical output + BitVec.ofNat 64 j) →
      final.mem[byte.toNat]? = s.mem[byte.toNat]?) ∧
    ∀ event ∈ events p s base state query output table excluded rows, ∀ a n,
      event.data = some (a,n) →
      (Borrowed state query table rows.length a n ∧ (Span ⟨state, extent⟩ a n ∨ Span ⟨query,16⟩ a n)) ∨
        (a = output ∧ n = 8 ∧ Span ⟨output,8⟩ a n)

def TerminationClaim : Prop := ∀ p s base state query output stop extent table excluded rows,
  EntryBoundary p s base state query output stop extent table excluded rows →
  ∃ final, Run p s final base state query output stop table excluded rows ∧
    (events p s base state query output table excluded rows).length ≤ 11 * rows.length + 10 ∧
    (∀ other trace, FirstReturn base stop s trace other →
      other = final ∧ trace = events p s base state query output table excluded rows) ∧
    ∀ event ∈ events p s base state query output table excluded rows, event.pc ≠ stop

def ConcurrencyClaim : Prop := ∀ p s base state query output stop extent table excluded rows,
  EntryBoundary p s base state query output stop extent table excluded rows →
  ∀ slots : List (List (Address × BitVec 8)),
  slots.length = (events p s base state query output table excluded rows).length + 1 →
  (∀ w ∈ slots.flatten, PeerSafe p base state query output stop table rows.length w.1) →
  ∃ final, Interleaves base stop (PeerSafe p base state query output stop table rows.length)
    s (events p s base state query output table excluded rows) final ∧ final.regs.get? .x10 = some 0#64 ∧
    OutputMatches p final output (answer p s query table excluded rows)

def PublicTraceClaim : Prop := ∀ p s t base state query output stop extent table excluded rows,
  EntryBoundary p s base state query output stop extent table excluded rows →
  EntryBoundary p t base state query output stop extent table excluded rows →
  mappedBytes (p.view s) query 8 = mappedBytes (p.view t) query 8 →
  ∃ left right, Run p s left base state query output stop table excluded rows ∧
    Run p t right base state query output stop table excluded rows ∧
    events p s base state query output table excluded rows = events p t base state query output table excluded rows

def DisclosureClaim : Prop := ∀ p s base state query output stop extent table excluded rows,
  EntryBoundary p s base state query output stop extent table excluded rows →
  ∃ final, Run p s final base state query output stop table excluded rows ∧ final.regs.get? .x10 = some 0#64 ∧
    final.mem = (patchWord s (p.physical output) (answer p s query table excluded rows)).mem

def timingSafe (instruction : instruction) : Bool :=
  match instruction with
  | .LOAD (_,_,_,false,8) | .LOAD (_,_,_,true,4) | .STORE (_,_,_,8)
  | .BTYPE (_,_,_,.BEQ) | .BTYPE (_,_,_,.BNE) | .RTYPE (_,_,_,.ADD)
  | .ITYPE (_,_,_,.ADDI) | .JAL (_, .Regidx 0) | .JALR (0, .Regidx 1, .Regidx 0) => true
  | _ => false

def TimingClaim : Prop := sites.all (fun s => timingSafe s.scalar) = true ∧
  ∀ p s base state query output stop extent table excluded rows,
  EntryBoundary p s base state query output stop extent table excluded rows →
  ∃ final, Run p s final base state query output stop table excluded rows ∧
    (events p s base state query output table excluded rows).length ≤ 11 * rows.length + 10

def EffectsClaim : Prop := ∀ p s base state query output stop extent table excluded rows,
  EntryBoundary p s base state query output stop extent table excluded rows →
  ∃ final, Run p s final base state query output stop table excluded rows ∧ Stable p s final ∧
    final.mem = (patchWord s (p.physical output) (answer p s query table excluded rows)).mem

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

end Libp2p.PeerOther.RISCV64
