import Proofs.PBSizeARM64
import Proofs.VarintLengthARM64Concurrency

set_option maxHeartbeats 10000000
set_option maxRecDepth 10000

namespace Libp2p.PBSize.ARM64

open Arm64
open Libp2p.VarintLength.ARM64
  (patchState applyStateWrites canRead_patch write8_allPerm read64_patch write64_commute_patch)

private theorem load_patch (base : BitVec 64) (s : State) (a : BitVec 64) (b : BitVec 8)
    (second : Bool) (outside : outsideWord (s.readReg64 (if second then .x1 else .x0)) a) :
    let src := if second then Reg.x1 else Reg.x0
    let dst := if second then Reg.x4 else Reg.x3
    (program base).evalInst (.ldr .W64 .X64 false dst (.Offset src 0)) (patchState s a b) =
      patchState ((program base).evalInst (.ldr .W64 .X64 false dst (.Offset src 0)) s) a b := by
  let address := s.readReg64 (if second then .x1 else .x0) + 0
  have apart : outsideWord address a := by simpa [address] using outside
  have readable := canRead_patch s.mem address a b apart
  have contents := read64_patch s.mem address a b apart
  cases second
  · change (if !(s.mem.write8 a b).canRead (s.readReg64 .x0 + 0) 8 then
        (patchState s a b).setStatus _ else
        ((patchState s a b).writeReg64 .x3 ((s.mem.write8 a b).read64 (s.readReg64 .x0 + 0))).advancePC) =
      patchState (if !s.mem.canRead (s.readReg64 .x0 + 0) 8 then
        s.setStatus _ else (s.writeReg64 .x3 (s.mem.read64 (s.readReg64 .x0 + 0))).advancePC) a b
    rw [show (s.mem.write8 a b).canRead (s.readReg64 .x0 + 0) 8 =
      s.mem.canRead (s.readReg64 .x0 + 0) 8 from readable,
      show (s.mem.write8 a b).read64 (s.readReg64 .x0 + 0) =
        s.mem.read64 (s.readReg64 .x0 + 0) from contents]
    split <;> rfl
  · change (if !(s.mem.write8 a b).canRead (s.readReg64 .x1 + 0) 8 then
        (patchState s a b).setStatus _ else
        ((patchState s a b).writeReg64 .x4 ((s.mem.write8 a b).read64 (s.readReg64 .x1 + 0))).advancePC) =
      patchState (if !s.mem.canRead (s.readReg64 .x1 + 0) 8 then
        s.setStatus _ else (s.writeReg64 .x4 (s.mem.read64 (s.readReg64 .x1 + 0))).advancePC) a b
    rw [show (s.mem.write8 a b).canRead (s.readReg64 .x1 + 0) 8 =
      s.mem.canRead (s.readReg64 .x1 + 0) 8 from readable,
      show (s.mem.write8 a b).read64 (s.readReg64 .x1 + 0) =
        s.mem.read64 (s.readReg64 .x1 + 0) from contents]
    split <;> rfl

private theorem store_patch (base : BitVec 64) (s : State) (a : BitVec 64) (b : BitVec 8)
    (outside : outsideWord (s.readReg64 .x2) a) :
    (program base).evalInst (.str .X64 .x4 (.Offset .x2 0)) (patchState s a b) =
      patchState ((program base).evalInst (.str .X64 .x4 (.Offset .x2 0)) s) a b := by
  change (if !(s.mem.write8 a b).canWrite (s.readReg64 .x2 + 0) 8 then _ else _) =
    patchState (if !s.mem.canWrite (s.readReg64 .x2 + 0) 8 then _ else _) a b
  simp only [Memory.canWrite, write8_allPerm, Memory.writeSized]
  split
  · rfl
  · change ((s.setMem ((s.mem.write8 a b).write64 (s.readReg64 .x2 + 0) (s.readReg64 .x4))).advancePC) = _
    have apart : ∀ i : Fin 8, a ≠ s.readReg64 .x2 + 0 + BitVec.ofNat 64 i.val := by
      intro i
      simpa using Ne.symm (outside i)
    rw [write64_commute_patch _ _ _ _ _ apart]
    rfl

private theorem eval_patch (base : BitVec 64) (s : State) (i : Fin 23) (a : BitVec 64) (v : BitVec 8)
    (apart : ∀ p, dataAddress s i = some p → outsideWord p a) :
    (program base).evalInst (instructions[i.val]'i.isLt) (patchState s a v) =
      patchState ((program base).evalInst (instructions[i.val]'i.isLt) s) a v := by
  have alternatives : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨
      i.val = 5 ∨ i.val = 6 ∨ i.val = 7 ∨ i.val = 8 ∨ i.val = 9 ∨ i.val = 10 ∨
      i.val = 11 ∨ i.val = 12 ∨ i.val = 13 ∨ i.val = 14 ∨ i.val = 15 ∨ i.val = 16 ∨
      i.val = 17 ∨ i.val = 18 ∨ i.val = 19 ∨ i.val = 20 ∨ i.val = 21 ∨ i.val = 22 := by omega
  rcases alternatives with eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq |
    eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq
  · have same : i = 0 := Fin.ext eq
    subst i
    exact load_patch base s a v false (apart _ rfl)
  · have same : i = 1 := Fin.ext eq
    subst i
    exact load_patch base s a v true (apart _ rfl)
  · have same : i = 2 := Fin.ext eq
    subst i
    rfl
  · have same : i = 3 := Fin.ext eq
    subst i
    rfl
  · have same : i = 4 := Fin.ext eq
    subst i
    rfl
  · have same : i = 5 := Fin.ext eq
    subst i
    rfl
  · have same : i = 6 := Fin.ext eq
    subst i
    rfl
  · have same : i = 7 := Fin.ext eq
    subst i
    change (if !s.pstate.c then (patchState s a v).setPC (s.pc + 16)
        else (patchState s a v).advancePC) =
      patchState (if !s.pstate.c then s.setPC (s.pc + 16) else s.advancePC) a v
    split <;> rfl
  · have same : i = 8 := Fin.ext eq
    subst i
    rfl
  · have same : i = 9 := Fin.ext eq
    subst i
    rfl
  · have same : i = 10 := Fin.ext eq
    subst i
    change (patchState s a v).setPC (s.pc + 0xfffffffffffffff0) =
      patchState (s.setPC (s.pc + 0xfffffffffffffff0)) a v
    exact Libp2p.VarintLength.ARM64.patch_setPC s a _ v
  · have same : i = 11 := Fin.ext eq
    subst i
    rfl
  · have same : i = 12 := Fin.ext eq
    subst i
    change (if !s.pstate.c then (patchState s a v).setPC (s.pc + 16)
        else (patchState s a v).advancePC) =
      patchState (if !s.pstate.c then s.setPC (s.pc + 16) else s.advancePC) a v
    split <;> rfl
  · have same : i = 13 := Fin.ext eq
    subst i
    rfl
  · have same : i = 14 := Fin.ext eq
    subst i
    rfl
  · have same : i = 15 := Fin.ext eq
    subst i
    change (patchState s a v).setPC (s.pc + 0xfffffffffffffff0) =
      patchState (s.setPC (s.pc + 0xfffffffffffffff0)) a v
    exact Libp2p.VarintLength.ARM64.patch_setPC s a _ v
  · have same : i = 16 := Fin.ext eq
    subst i
    rfl
  · have same : i = 17 := Fin.ext eq
    subst i
    change (if s.pstate.c then (patchState s a v).setPC (s.pc + 16)
        else (patchState s a v).advancePC) =
      patchState (if s.pstate.c then s.setPC (s.pc + 16) else s.advancePC) a v
    split <;> rfl
  · have same : i = 18 := Fin.ext eq
    subst i
    exact store_patch base s a v (apart _ rfl)
  · have same : i = 19 := Fin.ext eq
    subst i
    rfl
  · have same : i = 20 := Fin.ext eq
    subst i
    rfl
  · have same : i = 21 := Fin.ext eq
    subst i
    rfl
  · have same : i = 22 := Fin.ext eq
    subst i
    rfl

theorem StepAt.patch {base : BitVec 64} {s t : State} {i : Fin 23}
    (step : StepAt (program base) base i s t) (a : BitVec 64) (v : BitVec 8)
    (code : ∀ j : Fin 4, sitePC base i + BitVec.ofNat 64 j.val ≠ a)
    (data : ∀ p, dataAddress s i = some p → outsideWord p a) :
    StepAt (program base) base i (patchState s a v) (patchState t a v) := by
  cases step with
  | exec pc active fetched =>
    rw [← eval_patch base s i a v data]
    apply StepAt.exec (s := patchState s a v) pc active
    have same := Libp2p.VarintLength.ARM64.fetch_patch base s a v
      (by intro j; simpa [pc, sitePC] using code j)
    exact same.trans fetched

theorem StableFrame.trans {s t u : State} (one : StableFrame s t) (two : StableFrame t u) : StableFrame s u :=
  ⟨two.1.trans one.1, two.2.1.trans one.2.1, two.2.2.1.trans one.2.2.1,
    fun r preserved => (two.2.2.2 r preserved).trans (one.2.2.2 r preserved)⟩

private theorem writeFrame (s : State) (dst : BitVec 5) (v : BitVec 64)
    (scratch : dst.toNat < 7) (arg1 : dst ≠ 1) (arg2 : dst ≠ 2) :
    StableFrame s (s.writeReg64 (.gpr dst) v) := by
  have general : dst ≠ 31#5 := by
    intro eq
    subst dst
    contradiction
  have unchanged (r : BitVec 5) (ne : r ≠ dst) :
      (s.writeReg64 (.gpr dst) v).readReg64 (.gpr r) = s.readReg64 (.gpr r) := by
    simp [State.readReg64, State.writeReg64, RegFile.read, RegFile.write]
    rw [if_neg general]
    simp [ne]
  refine ⟨rfl, unchanged 1 (Ne.symm arg1), unchanged 2 (Ne.symm arg2), ?_⟩
  intro r stable
  apply unchanged
  intro eq
  subst r
  omega

private theorem setPC_keeps (s : State) (pc : BitVec 64) : StableFrame s (s.setPC pc) :=
  ⟨rfl, rfl, rfl, fun _ _ => rfl⟩

theorem StepAt.keeps {base : BitVec 64} {s t : State} {i : Fin 23}
    (step : StepAt (program base) base i s t) (running : t.status = .Running) :
    StableFrame s t := by
  cases step with
  | exec pc active fetched =>
    clear pc fetched active
    have alternatives : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨
        i.val = 5 ∨ i.val = 6 ∨ i.val = 7 ∨ i.val = 8 ∨ i.val = 9 ∨ i.val = 10 ∨
        i.val = 11 ∨ i.val = 12 ∨ i.val = 13 ∨ i.val = 14 ∨ i.val = 15 ∨ i.val = 16 ∨
        i.val = 17 ∨ i.val = 18 ∨ i.val = 19 ∨ i.val = 20 ∨ i.val = 21 ∨ i.val = 22 := by omega
    rcases alternatives with eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq |
      eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq
    · have same : i = 0 := Fin.ext eq
      subst i
      change StableFrame s (if !s.mem.canRead (s.readReg64 .x0 + 0) 8 then
          s.setStatus (.Exception "permission fault") else (s.writeReg64 (.gpr 3) (s.mem.read64 (s.readReg64 .x0 + 0))).advancePC)
      split
      · rename_i bad
        change (if !s.mem.canRead (s.readReg64 .x0 + 0) 8 then
            s.setStatus (.Exception "permission fault") else (s.writeReg64 (.gpr 3) (s.mem.read64 (s.readReg64 .x0 + 0))).advancePC).status = .Running at running
        rw [if_pos bad] at running
        contradiction
      · exact writeFrame s 3 _ (by decide) (by decide) (by decide)
    · have same : i = 1 := Fin.ext eq
      subst i
      change StableFrame s (if !s.mem.canRead (s.readReg64 .x1 + 0) 8 then
          s.setStatus (.Exception "permission fault") else (s.writeReg64 (.gpr 4) (s.mem.read64 (s.readReg64 .x1 + 0))).advancePC)
      split
      · rename_i bad
        change (if !s.mem.canRead (s.readReg64 .x1 + 0) 8 then
            s.setStatus (.Exception "permission fault") else (s.writeReg64 (.gpr 4) (s.mem.read64 (s.readReg64 .x1 + 0))).advancePC).status = .Running at running
        rw [if_pos bad] at running
        contradiction
      · exact writeFrame s 4 _ (by decide) (by decide) (by decide)
    · have same : i = 2 := Fin.ext eq
      subst i
      exact writeFrame s 3 _ (by decide) (by decide) (by decide)
    · have same : i = 3 := Fin.ext eq
      subst i
      exact writeFrame s 3 _ (by decide) (by decide) (by decide)
    · have same : i = 4 := Fin.ext eq
      subst i
      exact writeFrame s 5 _ (by decide) (by decide) (by decide)
    · have same : i = 5 := Fin.ext eq
      subst i
      exact writeFrame s 6 _ (by decide) (by decide) (by decide)
    · have same : i = 6 := Fin.ext eq
      subst i
      exact ⟨rfl, rfl, rfl, fun _ _ => rfl⟩
    · have same : i = 7 := Fin.ext eq
      subst i
      change StableFrame s (if !s.pstate.c then s.setPC (s.pc + 16) else s.advancePC)
      split <;> exact ⟨rfl, rfl, rfl, fun _ _ => rfl⟩
    · have same : i = 8 := Fin.ext eq
      subst i
      exact writeFrame s 3 _ (by decide) (by decide) (by decide)
    · have same : i = 9 := Fin.ext eq
      subst i
      exact writeFrame s 6 _ (by decide) (by decide) (by decide)
    · have same : i = 10 := Fin.ext eq
      subst i
      change StableFrame s (s.setPC (s.pc + 0xfffffffffffffff0))
      exact setPC_keeps s _
    · have same : i = 11 := Fin.ext eq
      subst i
      exact ⟨rfl, rfl, rfl, fun _ _ => rfl⟩
    · have same : i = 12 := Fin.ext eq
      subst i
      change StableFrame s (if !s.pstate.c then s.setPC (s.pc + 16) else s.advancePC)
      split <;> exact ⟨rfl, rfl, rfl, fun _ _ => rfl⟩
    · have same : i = 13 := Fin.ext eq
      subst i
      exact writeFrame s 5 _ (by decide) (by decide) (by decide)
    · have same : i = 14 := Fin.ext eq
      subst i
      exact writeFrame s 6 _ (by decide) (by decide) (by decide)
    · have same : i = 15 := Fin.ext eq
      subst i
      change StableFrame s (s.setPC (s.pc + 0xfffffffffffffff0))
      exact setPC_keeps s _
    · have same : i = 16 := Fin.ext eq
      subst i
      exact writeFrame s 4 _ (by decide) (by decide) (by decide)
    · have same : i = 17 := Fin.ext eq
      subst i
      change StableFrame s (if s.pstate.c then s.setPC (s.pc + 16) else s.advancePC)
      split <;> exact ⟨rfl, rfl, rfl, fun _ _ => rfl⟩
    · have same : i = 18 := Fin.ext eq
      subst i
      change StableFrame s (if !s.mem.canWrite (s.readReg64 .x2 + 0) 8 then
          s.setStatus (.Exception "permission fault") else (s.setMem (s.mem.write64 (s.readReg64 .x2 + 0) (s.readReg64 .x4))).advancePC)
      split
      · rename_i bad
        change (if !s.mem.canWrite (s.readReg64 .x2 + 0) 8 then
            s.setStatus (.Exception "permission fault") else (s.setMem (s.mem.write64 (s.readReg64 .x2 + 0) (s.readReg64 .x4))).advancePC).status = .Running at running
        rw [if_pos bad] at running
        contradiction
      · exact ⟨rfl, rfl, rfl, fun _ _ => rfl⟩
    · have same : i = 19 := Fin.ext eq
      subst i
      exact writeFrame s 0 _ (by decide) (by decide) (by decide)
    · have same : i = 20 := Fin.ext eq
      subst i
      exact ⟨rfl, rfl, rfl, fun _ _ => rfl⟩
    · have same : i = 21 := Fin.ext eq
      subst i
      exact writeFrame s 0 _ (by decide) (by decide) (by decide)
    · have same : i = 22 := Fin.ext eq
      subst i
      exact ⟨rfl, rfl, rfl, fun _ _ => rfl⟩

theorem Run.start_running {base : BitVec 64} {s t : State} {sites}
    (run : Run (program base) base sites s t) (running : t.status = .Running) :
    s.status = .Running := by
  cases run with
  | refl => exact running
  | step head _ =>
    cases head with
    | exec _ active _ => exact active

theorem Run.keeps {base : BitVec 64} {s t : State} {sites}
    (run : Run (program base) base sites s t) (running : t.status = .Running) :
    StableFrame s t := by
  induction run with
  | refl => exact ⟨rfl, rfl, rfl, fun _ _ => rfl⟩
  | step head tail ih => exact (head.keeps (tail.start_running running)).trans (ih running)

theorem dataAddress_agrees {s t : State} {site : Fin 23} (frame : StableFrame s t)
    (later : site ≠ 0) : dataAddress t site = dataAddress s site := by
  simp only [dataAddress, if_neg later, frame.2.1, frame.2.2.1]

theorem Run.observe_tail {base : BitVec 64} {start s t : State} {sites}
    (run : Run (program base) base sites s t) (running : t.status = .Running)
    (later : 0 ∉ sites) (frame : StableFrame start s) :
    Observed base (publicTrace start sites) s t := by
  induction run with
  | refl => exact .refl _
  | @step i trail a b final head tail ih =>
    have notZero : i ≠ 0 := by
      rintro rfl
      exact later List.mem_cons_self
    have headEvent := dataAddress_agrees frame notZero
    have rest := ih running (fun h => later (List.mem_cons_of_mem _ h))
      (frame.trans (head.keeps (tail.start_running running)))
    change Observed base ((i, dataAddress start i) :: publicTrace start trail) a final
    rw [← headEvent]
    exact .step head rest

theorem Run.observe {base : BitVec 64} {s t : State} {tail}
    (run : Run (program base) base (0 :: tail) s t) (running : t.status = .Running)
    (later : 0 ∉ tail) : Observed base (publicTrace s (0 :: tail)) s t := by
  cases run with
  | step head rest =>
    exact .step head (rest.observe_tail running later (head.keeps (rest.start_running running)))

private theorem no_zero_loop (first : Bool) (n : Nat) : 0 ∉ loopPath first n := by
  induction n with
  | zero => cases first <;> decide
  | succ n ih =>
    simp only [loopPath, List.replicate_succ, List.flatten_cons, List.mem_append] at ih ⊢
    intro member
    have step : 0 ∉ [loopSite first 0, loopSite first 1, loopSite first 2,
        loopSite first 3, loopSite first 4] := by cases first <;> decide
    rcases member with (h | h) | h
    · exact step h
    · exact ih (Or.inl h)
    · exact ih (Or.inr h)

theorem Run.observe_invocation {base : BitVec 64} {s t : State} {field length : UInt64}
    (run : Run (program base) base (callPath field length) s t) (running : t.status = .Running) :
    Observed base (publicTrace s (callPath field length)) s t := by
  apply run.observe running
  have k := no_zero_loop true (VarintLength.reference (key field) - 1)
  have l := no_zero_loop false (VarintLength.reference length - 1)
  have endPath : 0 ∉ finishPath (decide (2^64 ≤ size field length)) := by
    unfold finishPath
    split <;> decide
  simp [k, l, endPath]

theorem Observed.patch {base : BitVec 64} {s t : State} {trace}
    (run : Observed base trace s t) (a : BitVec 64) (v : BitVec 8)
    (code : ∀ event ∈ trace, ∀ j : Fin 4, sitePC base event.1 + BitVec.ofNat 64 j.val ≠ a)
    (data : ∀ event ∈ trace, ∀ p, event.2 = some p → outsideWord p a) :
    Observed base trace (patchState s a v) (patchState t a v) := by
  induction run with
  | refl => exact .refl _
  | @step i s t final trail head rest ih =>
    have member : (i, dataAddress s i) ∈ (i, dataAddress s i) :: trail := List.mem_cons_self
    have commute := StepAt.patch head a v (code _ member) (data _ member)
    have tail := ih (fun e h => code e (List.mem_cons_of_mem _ h))
      (fun e h => data e (List.mem_cons_of_mem _ h))
    have unchanged : dataAddress (patchState s a v) i = dataAddress s i := by
      unfold dataAddress
      rfl
    rw [← unchanged]
    exact Observed.step commute tail

theorem Observed.patches {base : BitVec 64} {s t : State} {trace}
    (run : Observed base trace s t) (writes : List (BitVec 64 × BitVec 8))
    (safe : ∀ w ∈ writes, Safe base trace w.1) :
    Observed base trace (applyStateWrites s writes) (applyStateWrites t writes) := by
  induction writes generalizing s t with
  | nil => exact run
  | cons w rest ih =>
    have allowed := safe w (by simp)
    exact ih (run.patch w.1 w.2 allowed.1 allowed.2) (fun x h => safe x (by simp [h]))

theorem Observed.schedule {base : BitVec 64} {s t : State} {trace}
    (run : Observed base trace s t) (schedule : List (List (BitVec 64 × BitVec 8)))
    (count : schedule.length = trace.length + 1)
    (safe : ∀ w ∈ schedule.flatten, Safe base trace w.1) :
    Interleaves base trace schedule s (applyStateWrites t schedule.flatten) := by
  induction trace generalizing s t schedule with
  | nil =>
    cases run
    cases schedule with
    | nil => simp at count
    | cons one rest =>
      cases rest with
      | nil => simpa using Interleaves.done (base := base) s one
      | cons _ _ => simp at count
  | cons event trail ih =>
    cases schedule with
    | nil => simp at count
    | cons peer rest =>
      have patched := run.patches peer (fun w h => safe w (by simp [h]))
      cases patched with
      | @step i initial mid final _ head tail =>
        have count' : rest.length = trail.length + 1 := by simp at count; omega
        have safe' (w) (h : w ∈ rest.flatten) : Safe base trail w.1 := by
          obtain ⟨code, data⟩ := safe w (by simp [h])
          exact ⟨fun e he => code e (List.mem_cons_of_mem _ he), fun e he =>
            data e (List.mem_cons_of_mem _ he)⟩
        have scheduled := Interleaves.next peer head (ih tail rest count' safe')
        simpa only [List.flatten_cons, applyStateWrites, List.foldl_append] using scheduled

end Libp2p.PBSize.ARM64
