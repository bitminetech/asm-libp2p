import Requirements.QOpenedRISCV64Equal
import Proofs.QOpenedRISCV64Verify
noncomputable section
namespace Libp2p.QOpened.RISCV64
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

local instance boundPlacement : Stream.RISCV64.Placement := streamPlacement
local instance boundResetPlacement : QReset.RISCV64.Placement := qResetPlacement

theorem timing : sites.all (fun x => timingSafe x.scalar) = true := by decide +kernel

theorem pieceUnique {k : Block} (h : Piece c p s t k) (g : Piece c p s u k) : t = u := by
  cases k with
  | code => exact segment_unique h g rfl
  | lookup =>
    obtain ⟨_,_,_,det⟩ := Stream.RISCV64.equal.termination _ _ _ h.1
    exact (det _ h.2.2.2).trans (det _ g.2.2.2).symm
  | cancel =>
    obtain ⟨_,_,_,det⟩ := StreamAbort.RISCV64.equal.termination _ _ _ h.1
    exact (det _ h.2).trans (det _ g.2).symm
  | resolve => exact resolveUnique h.1 h.2 g.2
  | create =>
    obtain ⟨_,_,_,det⟩ := StreamNew.RISCV64.equal.termination _ _ _ h.1
    exact (det _ h.2).trans (det _ g.2).symm
  | reject => exact rejectUnique h.1 h.2 g.2
  | bind => exact bindUnique h.1 h.2 g.2

theorem chainUnique {ks : List Block} (h : Chain c p s t ks) (g : Chain c p s u ks) : t = u := by
  induction ks generalizing s with
  | nil => exact Eq.trans (Eq.symm h) g
  | cons k ks ih =>
    obtain ⟨x,l,ls⟩ := h
    obtain ⟨y,r,rs⟩ := g
    cases pieceUnique l r
    exact ih ls rs


theorem childSafety {k : Block} (h : Piece c p s t k)
    (call : ∀ path, k ≠ .code path) : Safe c k ∧ Bounded c k := by
  cases k with
  | code xs => exact (call xs rfl).elim
  | lookup =>
    constructor
    · intro p s t g
      obtain ⟨_,_,_,_,safe⟩ := Stream.RISCV64.equal.memorySafety _ _ _ g.1
      exact safe
    · intro p s t g
      obtain ⟨_,_,limit⟩ := Stream.RISCV64.equal.timing.2.2 _ _ _ g.1
      rw [limit]
      repeat' first | omega | split
  | cancel =>
    obtain ⟨_,_,_,safe,_⟩ := StreamAbort.RISCV64.equal.memorySafety _ _ _ h.1
    obtain ⟨_,_,lim,_⟩ := StreamAbort.RISCV64.equal.termination _ _ _ h.1
    exact ⟨safe,lim⟩
  | resolve =>
    obtain ⟨_,_,_,_,safe,_⟩ := QConnOf.RISCV64.equal.memorySafety _ _ _ h.1
    obtain ⟨_,_,lim⟩ := QConnOf.RISCV64.equal.timing.2 _ _ _ h.1
    refine ⟨safe,?_⟩
    simp only [Bounded,lim,QConnOf.Lookup.stage]
    repeat' split
    all_goals decide
  | create =>
    obtain ⟨_,_,_,safe,_⟩ := StreamNew.RISCV64.equal.memorySafety _ _ _ h.1
    obtain ⟨_,_,lim,_⟩ := StreamNew.RISCV64.equal.termination _ _ _ h.1
    exact ⟨safe,lim⟩
  | reject =>
    obtain ⟨_,_,_,_,safe,_⟩ := QReset.RISCV64.equal.memorySafety _ _ _ h.1
    obtain ⟨_,_,lim⟩ := QReset.RISCV64.equal.timing.2.2 _ _ _ h.1
    refine ⟨safe,?_⟩
    simp only [Bounded,lim]
    repeat' split
    all_goals decide
  | bind =>
    obtain ⟨_,_,_,_,safe⟩ := QStreamBind.RISCV64.equal.memorySafety _ _ _ h.1
    obtain ⟨_,_,lim⟩ := QStreamBind.RISCV64.equal.timing.2 _ _ _ h.1
    refine ⟨safe,?_⟩
    simp only [Bounded,lim]
    repeat' split
    all_goals decide

end Libp2p.QOpened.RISCV64
