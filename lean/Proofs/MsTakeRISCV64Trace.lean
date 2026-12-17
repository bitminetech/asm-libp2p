import Requirements.MsTakeRISCV64Equal
import Proofs.ShellSizeRISCV64Steps
import Proofs.OnStreamCloseRISCV64Ops
import Proofs.KeepOutboundRISCV64BranchOps
import Proofs.MsTakeRISCV64Invariant
import Proofs.ObservedRISCV64
import Proofs.ShellSizeRISCV64Steps

noncomputable section
namespace Libp2p.MsTake.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 reg29 reg30 put28 put29 put30 reg31 put31)
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}

variable {i j : Fin 56}


theorem Permitted.append {xs ys : List Observation} (x : Permitted c xs) (y : Permitted c ys) :
    Permitted c (xs ++ ys) := by
  intro o h
  rcases List.mem_append.mp h with h|h
  · exact x o h
  · exact y o h

theorem allowedStep {j k : Nat} {l : Label} {f g : Stage}
    (h : Fits c.q j) (step : Step c.q j f l k g) : Permitted c (blockTrace c l) := by
  have lim := h.2
  have count := h.1
  cases step <;> simp [Permitted,blockTrace,event]
  all_goals
    repeat' first
      | apply And.intro
      | exact .inr (.inl ⟨rfl,.inl rfl⟩)
      | exact .inr (.inl ⟨rfl,.inr (.inl rfl)⟩)
      | exact .inr (.inr ⟨rfl,_,by omega,rfl⟩)
      | exact .inl (.inr ⟨rfl,.inr ⟨_,by omega,rfl⟩⟩)
      | exact .inl (.inr ⟨rfl,.inl ⟨_,by omega,rfl⟩⟩)

theorem allowedPath {j k xs f g} (h : Fits c.q j) (path : Path c.q j f xs k g) :
    Permitted c (xs.flatMap (blockTrace c)) := by
  induction path with
  | stop => simp [Permitted]
  | next step _ ih => exact (allowedStep h step).append (ih (step.fits h))

theorem safe {xs} (v : Valid c.q) (sch : Schedule c.q xs) : Permitted c (events c xs) := by
  have h : Fits c.q 0 := by simpa [Fits,size] using v.held
  have first : Permitted c (startPath c) := by
    simp [Permitted,startPath,event,Call.allowed,Call.readable,Call.field]
  have last : Permitted c (endPath c) := by
    simp [Permitted,endPath,event,Call.allowed,Call.writable]
  exact (first.append (allowedPath h sch.1)).append last

theorem cost {xs} (sch : Schedule c.q xs) : (events c xs).length ≤ 27 + 180*c.q.incoming.length := by
  have bound (ys : List Label) : (ys.flatMap (blockTrace c)).length ≤ 15*ys.length := by
    induction ys with
    | nil => simp
    | cons l ys ih =>
      have small : (blockTrace c l).length ≤ 15 := by
        unfold blockTrace
        cases l.block <;> simp
      rw [List.flatMap_cons,List.length_append,List.length_cons]
      omega
  have := bound xs
  have := sch.2
  simp only [events,List.length_append,startPath,endPath,List.length_cons,List.length_nil]
  omega

end Libp2p.MsTake.RISCV64
