import Proofs.CtlIdontwantRISCV64Execution
import Proofs.ShellSizeRISCV64Steps
import Proofs.OnStreamCloseRISCV64Ops
import Proofs.KeepOutboundRISCV64BranchOps
import Proofs.CtlIdontwantRISCV64Invariant
import Proofs.ObservedRISCV64
import Proofs.ShellSizeRISCV64Steps

noncomputable section
namespace Libp2p.CtlIdontwant.RISCV64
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

variable {i j : Fin 120}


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


theorem fieldGrant (k : Nat) (h : k < 8) : c.allowed (c.actions+word (8*k)) 8 :=
  .inl (.inl ⟨rfl,k,h,rfl⟩)

theorem copySafe (v : Valid c.q) {h x dst : Word} {j n : Nat}
    (hb : h < c.q.slots) (src : x.toNat+n ≤ c.q.input.length)
    (loc : dst = entry c.ring h+16+word j) (room : j+n ≤ 32) :
    Permitted c (copyTrace c n x dst) := by
  induction n generalizing j x dst with
  | zero => simp [Permitted,copyTrace]
  | succ n ih =>
    rw [copyTrace]
    apply Permitted.append
    · simp [Permitted,phase,mark,event,copyPath]
      exact ⟨.inl (.inr ⟨rfl,x.toNat,by omega,by simp [word]⟩),.inr (.inr ⟨rfl,h,hb,j,by omega,loc⟩)⟩
    apply ih (j:=j+1)
    · have := v.count
      simp [BitVec.toNat_add,Nat.mod_eq_of_lt (show x.toNat+1 < 2^64 by omega)]
      omega
    · simp [loc,word,BitVec.ofNat_add,BitVec.add_assoc]
    · omega

theorem insertSafe (v : Valid c.q) {o : Response} {h : Word} (hb : h < c.q.slots)
    (sz : Slice c.q o) (ok : usable o) : Permitted c (insertTrace c o h) := by
  unfold insertTrace
  apply Permitted.append
  · apply Permitted.append
    · apply Permitted.append
      · apply Permitted.append
        · simp [Permitted,phase,mark,event,choosePath]
          exact ⟨fieldGrant 6 (by decide),fieldGrant 2 (by decide)⟩
        split <;> simp [Permitted,phase,mark,event,wrapPath]
      simp [Permitted,phase,mark,event,movePath]
      exact .inr (.inl ⟨rfl,.inr (.inl rfl)⟩)
    simp [Permitted,phase,mark,event,stampPath]
    exact ⟨fieldGrant 5 (by decide),.inr (.inl ⟨rfl,.inr (.inr (.inr ⟨h,hb,.inl rfl⟩))⟩),
      .inr (.inl ⟨rfl,.inr (.inr (.inr ⟨h,hb,.inr rfl⟩))⟩)⟩
  exact copySafe (j:=0) v hb sz (by simp [word]) (by simpa using ok.2)

theorem reloadSafe : Permitted c (phase c reloadPath) := by
  simp [Permitted,phase,mark,event,reloadPath]
  exact fieldGrant 1 (by decide)

theorem takeSafe (v : Valid c.q) {o : Response} {h : Word} (hb : h < c.q.slots)
    (sz : Slice c.q o) (stop : Bool) : Permitted c (decisionTrace c (.take o h stop)) := by
  rw [decisionTrace]
  apply Permitted.append
  · apply Permitted.append
    · apply Permitted.append
      · simp [Permitted,phase,mark,event,absentPath,pickPath,spendPath,sizePath]
        exact fieldGrant 4 (by decide)
      split
      · exact insertSafe v hb sz (by assumption)
      simp [Permitted]
    simp [Permitted,phase,mark,event,testPath]
    exact fieldGrant 4 (by decide)
  split
  · simp [Permitted]
  exact reloadSafe

theorem allowedSearch {n f left head xs os} (v : Valid c.q) (h : Fits c.q n)
    (hb : head < c.q.slots) (p : Search c.q n f left head xs os) :
    Permitted c (xs.flatMap (roundTrace c)) := by
  induction p with
  | done path _ _ =>
    rw [List.flatMap_cons,List.flatMap_nil,List.append_nil,roundTrace]
    exact (allowedPath h path).append (by simp [Permitted,decisionTrace,phase,mark,event,absentPath])
  | skip path _ _ _ fit _ ih =>
    rw [List.flatMap_cons,roundTrace]
    apply Permitted.append _ (ih fit hb)
    apply Permitted.append (allowedPath h path)
    rw [decisionTrace]
    exact Permitted.append (by simp [Permitted,phase,mark,event,absentPath,pickPath]) reloadSafe
  | last path _ _ _ sz _ =>
    rw [List.flatMap_cons,List.flatMap_nil,List.append_nil,roundTrace]
    exact (allowedPath h path).append (takeSafe v hb sz true)
  | more path _ _ _ sz _ fit _ ih =>
    rw [List.flatMap_cons,roundTrace]
    apply Permitted.append ((allowedPath h path).append (takeSafe v hb sz false))
    apply ih fit
    unfold nextHead
    split
    · exact bump_bound _ hb
    exact hb

theorem safe {xs} (e : Boundary c p s) (sch : Schedule c.q xs) : Permitted c (events c xs) := by
  have start : Permitted c (openTrace c) := by
    unfold openTrace
    split
    · simp [Permitted,phase,mark,event,noSlotPath]
      exact fieldGrant 2 (by decide)
    split
    · apply Permitted.append
      · simp [Permitted,phase,mark,event,countedPath,checkPath]
        exact ⟨fieldGrant 2 (by decide),fieldGrant 7 (by decide),fieldGrant 3 (by decide),
          .inr (.inl ⟨rfl,.inr (.inr (.inl rfl))⟩),fieldGrant 4 (by decide)⟩
      split
      · simp [Permitted]
      simp [Permitted,phase,mark,event,initPath]
      exact ⟨by simpa [word] using fieldGrant (c:=c) 0 (by decide),fieldGrant 1 (by decide)⟩
    simp [Permitted,phase,mark,event,fullPath]
    exact ⟨fieldGrant 2 (by decide),fieldGrant 7 (by decide),fieldGrant 3 (by decide)⟩
  have rounds : Permitted c (xs.flatMap (roundTrace c)) := by
    unfold Schedule at sch
    split at sch
    · next h => exact allowedSearch e.valid (Nat.zero_le _) (e.headBound h.1.1) sch.1
    subst xs
    simp [Permitted]
  exact (start.append rounds).append (by simp [Permitted,phase,mark,event,exitPath])

theorem cost {xs : List Round} (sch : Schedule c.q xs) :
    (events c xs).length ≤ 20 + 830 * (c.q.input.length + 1) := by
  have bound (ys : List Label) : (ys.flatMap (blockTrace c)).length ≤ 24*ys.length := by
    induction ys with
    | nil => simp
    | cons l ys ih =>
      have small : (blockTrace c l).length ≤ 24 := by
        unfold blockTrace
        cases l.block <;> simp
      rw [List.flatMap_cons,List.length_append,List.length_cons]
      omega
  have cp (n : Nat) (x y : Word) : (copyTrace c n x y).length = n*7 := by
    induction n generalizing x y with
    | zero => simp [copyTrace]
    | succ n ih =>
      rw [copyTrace,List.length_append,ih]
      simp [phase,copyPath,Nat.add_mul,Nat.add_comm]
  have ins (o : Response) (head : Word) (fit : usable o) :
      (insertTrace c o head).length ≤ 240 := by
    have := fit.2
    simp only [insertTrace,List.length_append,cp]
    split <;> simp only [phase,List.length_map,List.length_append,List.length_nil,List.length_cons,noSlotPath,fullPath,countedPath,checkPath,initPath,absentPath,pickPath,spendPath,sizePath,choosePath,wrapPath,movePath,stampPath,copyPath,testPath,reloadPath,exitPath] <;> omega
  have dec (d : Decision) : (decisionTrace c d).length ≤ 278 := by
    cases d with
    | absent => simp [decisionTrace,phase,absentPath]
    | skip => simp [decisionTrace,phase,absentPath,pickPath,reloadPath]
    | take o h stop =>
      have small : (if usable o then insertTrace c o h else []).length ≤ 240 := by
        split
        · exact ins o h (by assumption)
        simp
      cases stop <;> simp only [decisionTrace,Bool.false_eq_true,↓reduceIte,phase,List.length_map,List.length_append,List.length_nil,List.length_cons,noSlotPath,fullPath,countedPath,checkPath,initPath,absentPath,pickPath,spendPath,sizePath,choosePath,wrapPath,movePath,stampPath,copyPath,testPath,reloadPath,exitPath] <;> omega
  have small (ls : List Label) (d : Decision) (h : ls.length ≤ 23) :
      (roundTrace c ⟨ls,d⟩).length ≤ 830 := by
    have := bound ls
    have := dec d
    simp only [roundTrace,List.length_append]
    omega
  have total {n f left head ys os} (p : Search c.q n f left head ys os) :
      (ys.flatMap (roundTrace c)).length ≤ 830 * ys.length := by
    induction p with
    | @done _ _ ls _ _ _ _ _ h _ =>
      simpa using small ls .absent h
    | @last _ _ ls _ o _ head _ h _ _ _ _ =>
      simpa using small ls (.take o head true) h
    | @skip _ _ ls _ _ _ _ _ _ _ h _ _ _ _ ih =>
      have := small ls .skip h
      rw [List.flatMap_cons,List.length_append,List.length_cons]
      omega
    | @more _ _ ls _ o _ head _ _ _ h _ _ _ _ _ _ ih =>
      have := small ls (.take o head false) h
      rw [List.flatMap_cons,List.length_append,List.length_cons]
      omega
  have rounds : (xs.flatMap (roundTrace c)).length ≤ 830 * (c.q.input.length + 1) := by
    unfold Schedule at sch
    split at sch
    · exact Nat.le_trans (total sch.1) (Nat.mul_le_mul_left _ sch.2)
    subst xs
    simp
  have start : (openTrace c).length ≤ 18 := by
    unfold openTrace
    split <;> (try split) <;> (try split) <;> simp only [phase,List.length_map,List.length_append,List.length_nil,List.length_cons,noSlotPath,fullPath,countedPath,checkPath,initPath,absentPath,pickPath,spendPath,sizePath,choosePath,wrapPath,movePath,stampPath,copyPath,testPath,reloadPath,exitPath] <;> decide
  simp only [events,List.length_append,phase,List.length_map,exitPath,List.length_cons,List.length_nil]
  omega


end Libp2p.CtlIdontwant.RISCV64
