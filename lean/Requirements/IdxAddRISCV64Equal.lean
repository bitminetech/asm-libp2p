import Models.IdxAddRISCV64Schedule
import Proofs.Baseline

namespace Libp2p.IdxAdd.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.MuxRst.RISCV64 (patchU32)

structure EntryBoundary (p : Placement) (s : Machine) (base state query stop : Address)
    (q : Request) (cells : Cells) : Prop where
  native : ∀ i < q.slots, Boundary p s base state query (slot state i) stop q.slots
  inputs : Inputs p s state query q cells

def resultAt (state : Address) (q : Request) (cells : Cells) : Address :=
  slot state (target q cells)

def answer (q : Request) (cells : Cells) : BitVec 32 :=
  reference q cells (target q cells)

def Run (s final : Machine) (base state query stop : Address)
    (q : Request) (cells : Cells) : Prop :=
  FirstReturn base stop s (publicTrace base state query q cells) final

def OutputMatches (p : Placement) (final : Machine) (output : Address) (word : BitVec 32) : Prop :=
  ∀ i < 4, (p.view final).byteAt (output + BitVec.ofNat 64 i) = (word >>> (8 * i)).setWidth 8

def ReferenceClaim : Prop := ∀ p s base state query stop q cells,
  EntryBoundary p s base state query stop q cells →
  ∃ final, Run s final base state query stop q cells ∧
    final.regs.get? .x10 = some 0#64 ∧
    OutputMatches p final (resultAt state q cells) (answer q cells)

def ABIClaim : Prop := ∀ p s base state query stop q cells,
  EntryBoundary p s base state query stop q cells →
  ∃ final, Run s final base state query stop q cells ∧ final.regs.get? .PC = some stop ∧
    ∀ r, volatile r = false → final.regs.get? r = s.regs.get? r

def MemoryClaim : Prop := ∀ p s base state query stop q cells,
  EntryBoundary p s base state query stop q cells →
  ∃ final, Run s final base state query stop q cells ∧
    (∀ byte, (∀ j < 4, byte ≠ p.physical (resultAt state q cells) + BitVec.ofNat 64 j) →
      final.mem[byte.toNat]? = s.mem[byte.toNat]?) ∧
    ∀ event ∈ publicTrace base state query q cells, ∀ a n,
      event.data = some (a,n) →
      (Borrowed state query q.slots a n ∧ (Span ⟨state, q.slots * 4⟩ a n ∨ Span ⟨query,24⟩ a n)) ∨
        (a = resultAt state q cells ∧ n = 4 ∧ Span ⟨resultAt state q cells,4⟩ a n)

def TerminationClaim : Prop := ∀ p s base state query stop q cells,
  EntryBoundary p s base state query stop q cells →
  ∃ final, Run s final base state query stop q cells ∧
    (publicTrace base state query q cells).length ≤ 8 * q.slots + 649 ∧
    (∀ other trace, FirstReturn base stop s trace other →
      other = final ∧ trace = publicTrace base state query q cells) ∧
    ∀ event ∈ publicTrace base state query q cells, event.pc ≠ stop

def ConcurrencyClaim : Prop := ∀ p s base state query stop q cells,
  EntryBoundary p s base state query stop q cells →
  ∀ slots : List (List (Address × BitVec 8)),
  slots.length = (publicTrace base state query q cells).length + 1 →
  (∀ w ∈ slots.flatten, PeerSafe p base state query (resultAt state q cells) stop q.slots w.1) →
  ∃ final, Interleaves base stop (PeerSafe p base state query (resultAt state q cells) stop q.slots)
    s (publicTrace base state query q cells) final ∧ final.regs.get? .x10 = some 0#64 ∧
    OutputMatches p final (resultAt state q cells) (answer q cells)

def PublicTraceClaim : Prop := ∀ p s t base state query stop q cells,
  EntryBoundary p s base state query stop q cells →
  EntryBoundary p t base state query stop q cells →
  ∃ left right, Run s left base state query stop q cells ∧
    Run t right base state query stop q cells ∧
    ∀ a b, FirstReturn base stop s a left → FirstReturn base stop t b right → a = b

def DisclosureClaim : Prop := ∀ p s base state query stop q cells,
  EntryBoundary p s base state query stop q cells →
  ∃ final, Run s final base state query stop q cells ∧ final.regs.get? .x10 = some 0#64 ∧
    final.mem = (patchU32 s (p.physical (resultAt state q cells)) (answer q cells)).mem

def timingSafe (instruction : instruction) : Bool :=
  match instruction with
  | .LOAD (_,_,_,false,8) | .LOAD (_,_,_,true,4) | .STORE (_,_,_,4)
  | .SHIFTIOP (_,_,_,.SLLI) | .SHIFTIOP (_,_,_,.SRLI) | .BTYPE (_,_,_,.BLTU)
  | .RTYPE (_,_,_,.AND) | .RTYPE (_,_,_,.SUB) | .RTYPE (_,_,_,.SLTU)
  | .BTYPE (_,_,_,.BEQ) | .BTYPE (_,_,_,.BNE) | .RTYPE (_,_,_,.ADD)
  | .ITYPE (_,_,_,.ADDI) | .JAL (_, .Regidx 0) | .JALR (0, .Regidx 1, .Regidx 0) => true
  | _ => false

def TimingClaim : Prop := sites.all (fun s => timingSafe s.scalar) = true ∧
  ∀ p s base state query stop q cells,
  EntryBoundary p s base state query stop q cells →
  ∃ final, Run s final base state query stop q cells ∧
    (publicTrace base state query q cells).length ≤ 8 * q.slots + 649

def EffectsClaim : Prop := ∀ p s base state query stop q cells,
  EntryBoundary p s base state query stop q cells →
  ∃ final, Run s final base state query stop q cells ∧ Stable p s final ∧
    final.mem = (patchU32 s (p.physical (resultAt state q cells)) (answer q cells)).mem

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

end Libp2p.IdxAdd.RISCV64
