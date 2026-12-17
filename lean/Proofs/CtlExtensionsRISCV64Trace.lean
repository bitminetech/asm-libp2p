import Requirements.CtlExtensionsRISCV64Equal
import Proofs.ShellSizeRISCV64Steps
import Proofs.OnStreamCloseRISCV64Ops
import Proofs.KeepOutboundRISCV64BranchOps
import Proofs.CtlExtensionsRISCV64Invariant
import Proofs.ObservedRISCV64
import Proofs.ShellSizeRISCV64Steps

noncomputable section
namespace Libp2p.CtlExtensions.RISCV64
open PbNext (Word word Byte source byteAt Fits Valid Stage Block Label Step Path Response empty invalid scalarResult addByte)
open PbNext (wideZero wideLow nextIndex nextShift nextByte)
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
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

variable {i j : Fin 95}


theorem Permitted.append {xs ys : List Observation} (x : Permitted c xs) (y : Permitted c ys) :
    Permitted c (xs ++ ys) := by
  intro o h
  rcases List.mem_append.mp h with h|h
  · exact x o h
  · exact y o h

theorem allowedStep {j k : Nat} {l : Label} {f g : Stage}
    (_h : Fits c.q j) (step : Step c.q j f l k g) : Permitted c (blockTrace c l) := by
  cases step <;> simp [Permitted,blockTrace,event]
  all_goals exact .inl (.inr ⟨rfl,j,by assumption,rfl⟩)

theorem allowedPath {j k xs f g} (h : Fits c.q j) (path : Path c.q j f xs k g) :
    Permitted c (xs.flatMap (blockTrace c)) := by
  induction path with
  | stop => simp [Permitted]
  | next step _ ih => exact (allowedStep h step).append (ih (step.fits h))

theorem decisions (d : Decision) : Permitted c (decisionTrace c d) := by
  cases d <;> simp [Permitted,decisionTrace,event,Call.allowed,Call.readable,Call.field]

theorem allowedSearch {n f prev xs v} (h : Fits c.q n) (p : Search c.q n f prev xs v) :
    Permitted c (xs.flatMap (roundTrace c)) := by
  induction p with
  | done path _ _ =>
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,roundTrace]
    exact (allowedPath h path).append (decisions _)
  | more path _ _ valid _ ih =>
    exact ((allowedPath h path).append (decisions _)).append (ih valid)

theorem safe {xs} (_v : Valid c.q) (sch : Schedule c.q xs) : Permitted c (events c xs) := by
  have h : Fits c.q 0 := Nat.zero_le _
  have first : Permitted c (startPath c) := by
    simp [Permitted,startPath,event,Call.allowed,Call.readable,Call.field]
  have last : Permitted c (endPath c (lastValue c.q)) := by
    unfold endPath
    split <;> simp [Permitted,event,Call.allowed,Call.writable]
  exact (first.append (allowedSearch h sch.1)).append last

theorem cost {xs} (sch : Schedule c.q xs) : (events c xs).length ≤ 24 + 580 * (c.q.input.length + 1) := by
  have bound (ys : List Label) : (ys.flatMap (blockTrace c)).length ≤ 24*ys.length := by
    induction ys with
    | nil => simp
    | cons l ys ih =>
      have small : (blockTrace c l).length ≤ 24 := by
        unfold blockTrace
        cases l.block <;> simp
      rw [List.flatMap_cons,List.length_append,List.length_cons]
      omega
  have small (ls : List Label) (d : Decision) (h : ls.length ≤ 23) :
      (roundTrace c ⟨ls,d⟩).length ≤ 580 := by
    have hd : (decisionTrace c d).length ≤ 18 := by cases d <;> simp [decisionTrace]
    have := bound ls
    simp only [roundTrace,List.length_append]
    omega
  have total {n f prev ys v} (p : Search c.q n f prev ys v) :
      (ys.flatMap (roundTrace c)).length ≤ 580 * ys.length := by
    induction p with
    | @done _ _ ls _ _ _ _ h _ =>
      simpa only [List.flatMap_cons,List.flatMap_nil,List.append_nil,List.length_cons,
        List.length_nil,Nat.zero_add,Nat.mul_one] using small ls .absent h
    | @more _ _ ls _ _ d _ _ _ _ _ h _ _ _ ih =>
      have := small ls d h
      rw [List.flatMap_cons,List.length_append,List.length_cons]
      omega
  have hx := total sch.1
  have := sch.2
  have endCost : (endPath c (lastValue c.q)).length ≤ 8 := by unfold endPath; split <;> simp
  simp only [events,List.length_append,List.length_map,startPath,List.length_cons,List.length_nil]
  omega


end Libp2p.CtlExtensions.RISCV64
