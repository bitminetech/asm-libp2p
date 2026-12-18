import Requirements.GossipPeerUpRISCV64Equal
import Proofs.GossipPeerUpRISCV64Verify
noncomputable section
namespace Libp2p.GossipPeerUp.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}



open SeenFind (AtByte)

private theorem fetch_injective {x y : Encoding} (same : Encoding.fetchResult x = Encoding.fetchResult y) :
    x = y := by
  cases x <;> cases y <;> simp_all [Encoding.fetchResult]

theorem segment_unique {base stop : Address} {s t u : Machine} {xs ys : List Observation}
    (h : Segment base stop s xs t) (g : Segment base stop s ys u) (len : xs.length = ys.length) : t = u := by
  induction h generalizing u ys with
  | done => cases g <;> simp_all
  | next site beforeReturn member pc fetched decoded retired tail ih =>
    cases g with
    | done => simp at len
    | next alternate _ _ _ fetched' decoded' retired' tail' =>
      have sameEncoding : site.encoding = alternate.encoding := by
        apply fetch_injective
        exact (EStateM.Result.ok.inj (fetched.symm.trans fetched')).1
      rw [sameEncoding] at decoded retired
      have sameInstr := (EStateM.Result.ok.inj (decoded.symm.trans decoded')).1
      rw [sameInstr] at retired
      have sameState := (EStateM.Result.ok.inj (retired.symm.trans retired')).2
      cases sameState
      exact ih tail' (Nat.succ.inj len)





theorem timing : sites.all (fun x => timingSafe x.scalar) = true := by decide +kernel

theorem pieceUnique {k : Block} (h : Piece c p s t k) (g : Piece c p s u k) : t = u := by
  cases k with
  | code => exact segment_unique h g rfl
  | lookup =>
    obtain ⟨_,_,_,det⟩ := DwRing.RISCV64.equal.termination _ _ _ h.1
    exact (det _ _ h.2).1.trans (det _ _ g.2).1.symm
  | resolve =>
    obtain ⟨_,_,_,det⟩ := StreamIndex.RISCV64.equal.termination _ _ _ h.1
    exact (det _ _ h.2).1.trans (det _ _ g.2).1.symm
  | attempt => exact StreamOpen.RISCV64.chainUnique h.2 g.2
  | wipe =>
    obtain ⟨_,a,_⟩ := h.2.2.2
    obtain ⟨_,b,_⟩ := g.2.2.2
    exact (a.unique b).2

theorem chainUnique {ks : List Block} (h : Chain c p s t ks) (g : Chain c p s u ks) : t = u := by
  induction ks generalizing s with
  | nil => exact Eq.trans (Eq.symm h) g
  | cons k ks ih =>
    obtain ⟨x,l,ls⟩ := h
    obtain ⟨y,r,rs⟩ := g
    cases pieceUnique l r
    exact ih ls rs

theorem boundPiece (e : Boundary c p u) {k : Block} (h : Piece c p s t k) :
    cost c k ≤ budget c k := by
  cases k with
  | code => exact Nat.le_refl _
  | lookup => exact Nat.le_refl _
  | resolve => exact Nat.le_refl _
  | attempt => exact StreamOpen.RISCV64.boundChain h.2
  | wipe =>
    obtain ⟨_,_,_,limit⟩ := Zero.RISCV64.equal.termination _ _ _ _ _ _ _ h.1
    rw [h.2.1, show (word (bytes c.q)).toNat = bytes c.q from bytesLimit e.valid] at limit
    exact limit

theorem boundChain (e : Boundary c p u) {ks : List Block} (h : Chain c p s t ks) :
    (ks.map (cost c)).sum ≤ (ks.map (budget c)).sum := by
  induction ks generalizing s with
  | nil => exact Nat.le_refl _
  | cons k ks ih =>
    obtain ⟨_,l,ls⟩ := h
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (boundPiece e l) (ih ls)


theorem childSafety (e : Boundary c p u) {k : Block} (h : Piece c p s t k)
    (call : ∀ path, k ≠ .code path) : Safe c k := by
  cases k with
  | code xs => exact (call xs rfl).elim
  | lookup =>
    obtain ⟨_,_,_,_,safe⟩ := DwRing.RISCV64.equal.memorySafety _ _ _ h.1
    exact safe
  | resolve =>
    obtain ⟨_,_,_,_,safe⟩ := StreamIndex.RISCV64.equal.memorySafety _ _ _ h.1
    exact safe
  | attempt => exact StreamOpen.RISCV64.safe h.1 h.2
  | wipe =>
    obtain ⟨_,_,safe,_⟩ := Zero.RISCV64.equal.memorySafety _ _ _ _ _ _ _ h.1
    rw [h.2.1, show (word (bytes c.q)).toNat = bytes c.q from bytesLimit e.valid] at safe
    exact safe

end Libp2p.GossipPeerUp.RISCV64
