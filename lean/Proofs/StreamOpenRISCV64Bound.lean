import Requirements.StreamOpenRISCV64Equal
import Proofs.StreamOpenRISCV64Transfer
import Proofs.StreamOpenRISCV64Calls
noncomputable section
namespace Libp2p.StreamOpen.RISCV64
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
  | alloc =>
    obtain ⟨_,_,_,det⟩ := StreamNew.RISCV64.equal.termination _ _ _ h.1
    exact (det _ h.2).trans (det _ g.2).symm
  | greet =>
    obtain ⟨_,_,_,det⟩ := StreamMsOut.RISCV64.equal.termination _ _ _ h.1
    exact (det _ h.2).trans (det _ g.2).symm
  | offer =>
    obtain ⟨_,_,_,det⟩ := StreamPropose.RISCV64.equal.termination _ _ _ h.1
    exact (det _ h.2).trans (det _ g.2).symm
  | dispose =>
    obtain ⟨_,_,_,det⟩ := StreamFree.RISCV64.equal.termination _ _ _ h.1
    exact (det _ h.2).trans (det _ g.2).symm
  | drop =>
    obtain ⟨_,_,_,_,det⟩ := HeapFree.RISCV64.equal.termination _ _ _ h.1
    exact (det _ h.2).trans (det _ g.2).symm

theorem chainUnique {ks : List Block} (h : Chain c p s t ks) (g : Chain c p s u ks) : t = u := by
  induction ks generalizing s with
  | nil => exact Eq.trans (Eq.symm h) g
  | cons k ks ih =>
    obtain ⟨x,l,ls⟩ := h
    obtain ⟨y,r,rs⟩ := g
    cases pieceUnique l r
    exact ih ls rs

theorem boundPiece {k : Block} (h : Piece c p s t k) : cost c k ≤ budget c k := by
  cases k with
  | code => exact Nat.le_refl _
  | alloc =>
    obtain ⟨_,_,lim,_⟩ := StreamNew.RISCV64.equal.termination _ _ _ h.1
    exact lim
  | greet =>
    obtain ⟨_,_,lim,_⟩ := StreamMsOut.RISCV64.equal.termination _ _ _ h.1
    exact lim
  | offer =>
    obtain ⟨_,_,lim,_⟩ := StreamPropose.RISCV64.equal.termination _ _ _ h.1
    exact lim
  | dispose =>
    obtain ⟨_,_,lim,_⟩ := StreamFree.RISCV64.equal.termination _ _ _ h.1
    exact lim
  | drop =>
    obtain ⟨_,_,lim,_⟩ := HeapFree.RISCV64.equal.termination _ _ _ h.1
    exact lim

theorem boundChain {ks : List Block} (h : Chain c p s t ks) :
    (ks.map (cost c)).sum ≤ (ks.map (budget c)).sum := by
  induction ks generalizing s with
  | nil => exact Nat.le_refl _
  | cons k ks ih =>
    obtain ⟨_,l,ls⟩ := h
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (boundPiece l) (ih ls)

theorem childSafety {k : Block} (h : Piece c p s t k)
    (call : ∀ path, k ≠ .code path) : Safe c k := by
  cases k with
  | code xs => exact (call xs rfl).elim
  | alloc =>
    obtain ⟨_,_,_,ok ,_⟩ := StreamNew.RISCV64.equal.memorySafety _ _ _ h.1
    exact ok
  | greet =>
    obtain ⟨_,_,_,ok⟩ := StreamMsOut.RISCV64.equal.memorySafety _ _ _ h.1
    exact ok
  | offer =>
    obtain ⟨_,_,_,ok⟩ := StreamPropose.RISCV64.equal.memorySafety _ _ _ h.1
    exact ok
  | dispose =>
    obtain ⟨_,_,_,ok ,_⟩ := StreamFree.RISCV64.equal.memorySafety _ _ _ h.1
    exact ok
  | drop =>
    obtain ⟨_,_,_,ok⟩ := HeapFree.RISCV64.equal.memorySafety _ _ _ h.1
    exact ok

end Libp2p.StreamOpen.RISCV64
