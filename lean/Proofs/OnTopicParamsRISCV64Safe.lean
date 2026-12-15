import Requirements.OnTopicParamsRISCV64Equal
import Proofs.OnTopicParamsRISCV64Verify
noncomputable section
namespace Libp2p.OnTopicParams.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 reg29 reg30 put28 put29 put30)
set_option maxRecDepth 100000
set_option maxHeartbeats 7500000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}



theorem footprintStep (e : Boundary c p s) (f : Footprint c p s t)
    {a : Address} (w : c.writable a) (x : Word) : Footprint c p s (storeWord p t a x) := by
  intro b hb
  refine Eq.trans ?_ (f b hb)
  apply ShellPollSet.RISCV64.patchWord_outside
  intro i hi eq
  exact hb _ (wordOwned e w i hi) (eq.trans (e.contiguous _ w i hi).symm)


theorem fillSafe (e : Boundary c p s) {i : Nat} (hi : i < c.q.entries.length)
    (j n : Nat) (bound : j+n = 55) (f : Footprint c p s t) :
    Footprint c p s (fill c.q (storeWord p) (c.row i+16) j t n) := by
  induction n generalizing t j with
  | zero => exact f
  | succ n ih =>
    rw [fill]
    apply ih (j+1) (by omega)
    exact footprintStep e f (.inr ⟨i,hi,.inr (.inr ⟨j,by omega,rfl⟩)⟩) _

theorem present (e : Boundary c p s) (h : search c.q ≠ sentinel) :
    (search c.q).toNat < c.q.entries.length := by
  obtain ⟨_,_,_,found⟩ := OnTopicParamsSearch.RISCV64.call e.scan
  exact (found.present h).1

theorem footprint (e : Boundary c p s) : Footprint c p s (result c p s) := by
  rw [result,reference]
  refine footprintStep e ?_ (.inl rfl) _
  rw [update]
  split
  case isFalse h =>
    have hi := present e h
    exact fillSafe e hi 38 17 rfl
      (footprintStep e (fun _ _ => rfl) (.inr ⟨_,hi,.inr (.inl rfl)⟩) _)
  cases h : slot c.q with
  | none => exact fun _ _ => rfl
  | some i =>
    have hi := ((outcome (q:=c.q) e.scan.valid).2.2 i h).1
    rw [install]
    refine fillSafe e hi 0 55 rfl ?_
    exact footprintStep e (footprintStep e (fun _ _ => rfl) (.inr ⟨i,hi,.inl rfl⟩) 1)
      (.inr ⟨i,hi,.inr (.inl rfl)⟩) 2

def allowed (c : Call) (o : Observation) :=
  ∀ a n, o.data = some (a,n) → c.readable a n ∨ (n = 8 ∧ c.writable a)

theorem copiesSafe {i : Nat} (hi : i < c.q.entries.length) (j n : Nat) (len : j+n = 55) :
    ∀ o ∈ copies c (c.row i) j n, allowed c o := by
  induction n generalizing j with
  | zero => simp [copies]
  | succ n ih =>
    rw [copies,List.forall_mem_append]
    refine ⟨?_,ih (j+1) (by omega)⟩
    simp [copyTrace,allowed,event]
    exact ⟨.inl ⟨rfl,.inr ⟨j,by omega,rfl⟩⟩,.inr (.inr ⟨i,hi,.inr (.inr ⟨j,by omega,rfl⟩)⟩)⟩

theorem walkSafe (i : Nat) (rows : List Entry) (len : i+rows.length = c.q.entries.length) :
    ∀ o ∈ walk c (c.row i) rows, allowed c o := by
  induction rows generalizing i with
  | nil => simp [walk,allowed,event]
  | cons row rows ih =>
    have hi : i < c.q.entries.length := by simp at len; omega
    rw [walk,List.forall_mem_append]
    constructor
    · simp [allowed,event]
      exact .inl ⟨rfl,.inl ⟨i,hi,.inl rfl⟩⟩
    split <;> rw [List.forall_mem_append]
    · rw [← rowNext]
      exact ⟨by simp [allowed,event],ih (i+1) (by simp at len; omega)⟩
    · rw [List.forall_mem_append]
      refine ⟨?_,copiesSafe hi 0 55 rfl,by simp [tailTrace,allowed,event]⟩
      simp [markTrace,allowed,event]
      exact ⟨.inr (.inr ⟨i,hi,.inl rfl⟩),.inr (.inr ⟨i,hi,.inr (.inl rfl)⟩)⟩

end Libp2p.OnTopicParams.RISCV64
