import Proofs.MsIsARM64Invocation

namespace Libp2p.MsIs.ARM64

open Arm64 Discv5.Baseline
open ByteEquality.ARM64 (Event DataAccess)
open MplexHeader (Span)
open MplexHeader.ARM64.Memory (Agree)
open Copy.ARM64 (Peer Spares)
open VarintLength.ARM64 (patchState applyStateWrites applyStateWrites_append
  read64_patch canRead_patch write64_commute_patch write8_allPerm)

set_option linter.unusedSimpArgs false
set_option maxRecDepth 8000
set_option maxHeartbeats 4500000

private theorem fetch_patch {base : Address} {s : State} {a : Address} {b : BitVec 8}
    (away : ¬ Span s.pc 4 a) :
    (program base).fetchMem (patchState s a b).mem (patchState s a b).pc =
      (program base).fetchMem s.mem s.pc := by
  have agree : Agree (patchState s a b).mem s.mem s.pc 4 := by
    intro q member
    have distinct : q ≠ a := fun eq => away (eq ▸ member)
    simp [patchState, State.setMem, Memory.write8, distinct]
  change (program base).fetchMem (patchState s a b).mem s.pc = _
  unfold Program.fetchMem
  rw [agree.canExec, agree.read32]

private theorem observed_patch (s : State) (a : Address) (b : BitVec 8) (inst : Instr) :
    observed (patchState s a b) inst = observed s inst := by
  cases inst <;> try rfl
  all_goals split <;> rfl

private theorem observed_pc (s : State) (inst : Instr) : (observed s inst).1 = s.pc := rfl

private theorem pair_store (m : Memory) (p a left right : Address) (b : BitVec 8)
    (one : ¬ Span p 8 a) (two : ¬ Span (p + 8#64) 8 a) :
    (((m.write8 a b).write64 p left).write64 (p + 8#64) right) =
      (((m.write64 p left).write64 (p + 8#64) right).write8 a b) := by
  rw [write64_commute_patch _ _ _ _ _ (fun i eq => one ⟨i.val, i.isLt, eq⟩),
    write64_commute_patch _ _ _ _ _ (fun i eq => two ⟨i.val, i.isLt, eq⟩)]

private theorem word_read (s : State) (p a : Address) (b : BitVec 8)
    (away : ¬ Span p 8 a) (grant : s.mem.canRead p 8 = true) :
    (patchState s a b).mem.canRead p 8 = true :=
  (canRead_patch _ _ _ _ (fun i eq => away ⟨i.val, i.isLt, eq.symm⟩)).trans grant

private theorem word_write (s : State) (p a : Address) (b : BitVec 8)
    (grant : s.mem.canWrite p 8 = true) : (patchState s a b).mem.canWrite p 8 = true :=
  (write8_allPerm _ _ _ _ _ _).trans grant


private theorem apart {s : State} {i : Instr} {a p : Address} {wr : Bool}
    (safe : Spares a (observed s i)) (seen : (⟨p, 8, wr⟩ : DataAccess) ∈ (observed s i).2) :
    ¬ Span p 8 a := by
  rintro ⟨j, fits, eq⟩
  exact safe.2 _ seen j fits eq

private theorem grantsPatch (s : State) (a : Address) (b : BitVec 8) (i : Instr)
    (old : granted s i) (away : Spares a (observed s i))
    (width : ∀ x ∈ (observed s i).2, x.count = 8) :
    granted (patchState s a b) i := by
  constructor
  · intro x seen
    rw [observed_patch] at seen
    have fixed := width x seen
    have fact := old.1 x seen
    rcases x with ⟨p, n, write⟩
    change n = 8 at fixed
    subst n
    cases write
    · exact word_read s p a b (apart away seen) fact
    · exact word_write s p a b fact
  · cases i <;> try exact old.2
    all_goals split <;> exact old.2

private theorem widths (s : State) (i : Site) :
    ∀ x ∈ (observed s instructions[i.val]!).2, x.count = 8 := by
  have exhaustive : ∀ j : Site, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 ∨ j = 16 ∨ j = 17 ∨ j = 18 ∨ j = 19 := by decide +kernel
  rcases exhaustive i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · intro x h
    let p := (evalAddrMode s (.PreIndex .sp (-64#64))).1
    change x ∈ [⟨p, 8, true⟩, ⟨p + 8#64, 8, true⟩] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> rfl
  · intro x h
    change x ∈ ([] : List DataAccess) at h
    cases h
  · intro x h
    let p := (evalAddrMode s (.Offset .x2 0)).1
    change x ∈ [⟨p, 8, false⟩] at h
    rw [List.mem_singleton.mp h]
  · intro x h
    let p := (evalAddrMode s (.Offset .x3 0)).1
    change x ∈ [⟨p, 8, true⟩] at h
    rw [List.mem_singleton.mp h]
  · intro x h
    change x ∈ ([] : List DataAccess) at h
    cases h
  · intro x h
    change x ∈ ([] : List DataAccess) at h
    cases h
  · intro x h
    let p := (evalAddrMode s (.Offset .x0 16)).1
    change x ∈ [⟨p, 8, false⟩] at h
    rw [List.mem_singleton.mp h]
  · intro x h
    let p := (evalAddrMode s (.Offset .x0 8)).1
    change x ∈ [⟨p, 8, false⟩] at h
    rw [List.mem_singleton.mp h]
  · intro x h
    change x ∈ ([] : List DataAccess) at h
    cases h
  · intro x h
    change x ∈ ([] : List DataAccess) at h
    cases h
  · intro x h
    let p := (evalAddrMode s (.Offset .sp 16#64)).1
    change x ∈ [⟨p, 8, true⟩, ⟨p + 8#64, 8, true⟩] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> rfl
  · intro x h
    let p := (evalAddrMode s (.Offset .sp 32#64)).1
    change x ∈ [⟨p, 8, true⟩, ⟨p + 8#64, 8, true⟩] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> rfl
  · intro x h
    let p := (evalAddrMode s (.Offset .sp 48#64)).1
    change x ∈ [⟨p, 8, true⟩, ⟨p + 8#64, 8, true⟩] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> rfl
  · intro x h
    change x ∈ ([] : List DataAccess) at h
    cases h
  · intro x h
    change x ∈ ([] : List DataAccess) at h
    cases h
  · intro x h
    change x ∈ ([] : List DataAccess) at h
    cases h
  · intro x h
    change x ∈ ([] : List DataAccess) at h
    cases h
  · intro x h
    change x ∈ ([] : List DataAccess) at h
    cases h
  · intro x h
    let p := (evalAddrMode s (.PostIndex .sp 64#64)).1
    change x ∈ [⟨p, 8, false⟩, ⟨p + 8#64, 8, false⟩] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> rfl
  · intro x h
    change x ∈ ([] : List DataAccess) at h
    cases h

private theorem callerPatch (base : Address) (s : State) (i : Site) (a : Address) (b : BitVec 8)
    (grant : granted s instructions[i.val]!) (safe : Spares a (observed s instructions[i.val]!)) :
    (program base).evalInst instructions[i.val]! (patchState s a b) =
      patchState ((program base).evalInst instructions[i.val]! s) a b := by
  have exhaustive : ∀ j : Site, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 ∨ j = 16 ∨ j = 17 ∨ j = 18 ∨ j = 19 := by decide +kernel
  rcases exhaustive i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · let p := s.sp - 64#64
    have left : (⟨p, 8, true⟩ : DataAccess) ∈ (observed s instructions[(0 : Nat)]!).2 := by
      simp [p, instructions, observed, evalAddrMode, State.readReg64, BitVec.sub_eq_add_neg]
    have right : (⟨p + 8#64, 8, true⟩ : DataAccess) ∈ (observed s instructions[(0 : Nat)]!).2 := by
      simp [p, instructions, observed, evalAddrMode, State.readReg64, BitVec.sub_eq_add_neg]
    have aligned : s.spAligned = true := grant.2 rfl
    have w0 := grant.1 _ left
    have w1 := grant.1 _ right
    change (program base).evalInst instructions[0]! (patchState s a b) =
      patchState ((program base).evalInst instructions[0]! s) a b
    rw [spill base (patchState s a b) aligned (word_write s p a b w0) (word_write s _ a b w1),
      spill base s aligned w0 w1]
    change ((s.setMem (((s.mem.write8 a b).write64 p (s.readReg64 .x29)).write64
      (p + 8#64) (s.readReg64 .lr))).writeReg64 .sp p).advancePC = _
    rw [pair_store s.mem p a _ _ b (apart safe left) (apart safe right)]
    rfl
  · rfl
  · let p := s.readReg64 .x2
    have member : (⟨p, 8, false⟩ : DataAccess) ∈ (observed s instructions[(2 : Nat)]!).2 := by
      simp [p, instructions, observed, evalAddrMode, State.readReg64]
    have seen := grant.1 _ member
    have away := apart safe member
    change (program base).evalInst instructions[2]! (patchState s a b) =
      patchState ((program base).evalInst instructions[2]! s) a b
    rw [loadLength base (patchState s a b) (word_read s p a b away seen), loadLength base s seen]
    change ((s.setMem (s.mem.write8 a b)).writeReg64 (Reg.gpr 9) ((s.mem.write8 a b).read64 p)).advancePC = _
    rw [read64_patch _ _ _ _ (fun i hit => away ⟨i.val, i.isLt, hit.symm⟩)]
    rfl
  · let p := s.readReg64 .x3
    have member : (⟨p, 8, true⟩ : DataAccess) ∈ (observed s instructions[(3 : Nat)]!).2 := by
      simp [p, instructions, observed, evalAddrMode, State.readReg64]
    have seen := grant.1 _ member
    have away := apart safe member
    change (program base).evalInst instructions[3]! (patchState s a b) =
      patchState ((program base).evalInst instructions[3]! s) a b
    rw [clearOutput base (patchState s a b) (word_write s p a b seen), clearOutput base s seen]
    change (s.setMem ((s.mem.write8 a b).write64 p 0)).advancePC = _
    rw [write64_commute_patch _ _ _ _ _ (fun i hit => away ⟨i.val, i.isLt, hit⟩)]
    rfl
  · rfl
  · change (if s.pstate.c && !s.pstate.z then (patchState s a b).setPC (s.pc + 48#64)
      else (patchState s a b).advancePC) =
      patchState (if s.pstate.c && !s.pstate.z then s.setPC (s.pc + 48#64)
        else s.advancePC) a b
    split <;> rfl
  · let p := s.readReg64 .x0 + 16#64
    have member : (⟨p, 8, false⟩ : DataAccess) ∈ (observed s instructions[(6 : Nat)]!).2 := by
      simp [p, instructions, observed, evalAddrMode, State.readReg64]
    have seen := grant.1 _ member
    have away := apart safe member
    change (program base).evalInst instructions[6]! (patchState s a b) =
      patchState ((program base).evalInst instructions[6]! s) a b
    change (program base).evalInst (.ldr .W64 .X64 false (Reg.gpr 10) (.Offset .x0 16#64)) (patchState s a b) =
      patchState ((program base).evalInst (.ldr .W64 .X64 false (Reg.gpr 10) (.Offset .x0 16#64)) s) a b
    rw [loadRecord _ _ _ _ (word_read s p a b away seen), loadRecord _ _ _ _ seen]
    change ((s.setMem (s.mem.write8 a b)).writeReg64 (Reg.gpr 10) ((s.mem.write8 a b).read64 p)).advancePC = _
    rw [read64_patch _ _ _ _ (fun i hit => away ⟨i.val, i.isLt, hit.symm⟩)]
    rfl
  · let p := s.readReg64 .x0 + 8#64
    have member : (⟨p, 8, false⟩ : DataAccess) ∈ (observed s instructions[(7 : Nat)]!).2 := by
      simp [p, instructions, observed, evalAddrMode, State.readReg64]
    have seen := grant.1 _ member
    have away := apart safe member
    change (program base).evalInst instructions[7]! (patchState s a b) =
      patchState ((program base).evalInst instructions[7]! s) a b
    change (program base).evalInst (.ldr .W64 .X64 false (Reg.gpr 11) (.Offset .x0 8#64)) (patchState s a b) =
      patchState ((program base).evalInst (.ldr .W64 .X64 false (Reg.gpr 11) (.Offset .x0 8#64)) s) a b
    rw [loadRecord _ _ _ _ (word_read s p a b away seen), loadRecord _ _ _ _ seen]
    change ((s.setMem (s.mem.write8 a b)).writeReg64 (Reg.gpr 11) ((s.mem.write8 a b).read64 p)).advancePC = _
    rw [read64_patch _ _ _ _ (fun i hit => away ⟨i.val, i.isLt, hit.symm⟩)]
    rfl
  · rfl
  · rfl
  · let p := s.sp + 16#64
    have left : (⟨p, 8, true⟩ : DataAccess) ∈ (observed s instructions[(10 : Nat)]!).2 := by
      simp [p, instructions, observed, evalAddrMode, State.readReg64, BitVec.sub_eq_add_neg]
    have right : (⟨p + 8#64, 8, true⟩ : DataAccess) ∈ (observed s instructions[(10 : Nat)]!).2 := by
      simp [p, instructions, observed, evalAddrMode, State.readReg64, BitVec.sub_eq_add_neg]
    have aligned : s.spAligned = true := grant.2 rfl
    have w0 := grant.1 _ left
    have w1 := grant.1 _ right
    change (program base).evalInst (.stp .W64 (Reg.gpr 12) (Reg.gpr 10) (.Offset .sp 16#64))
      (patchState s a b) = patchState ((program base).evalInst
        (.stp .W64 (Reg.gpr 12) (Reg.gpr 10) (.Offset .sp 16#64)) s) a b
    rw [storePair _ (patchState s a b) _ _ _ aligned (word_write s p a b w0) (word_write s _ a b w1),
      storePair _ s _ _ _ aligned w0 w1]
    change (s.setMem (((s.mem.write8 a b).write64 p (s.readReg64 (Reg.gpr 12))).write64
      (p + 8#64) (s.readReg64 (Reg.gpr 10)))).advancePC = _
    rw [pair_store s.mem p a _ _ b (apart safe left) (apart safe right)]
    rfl
  · let p := s.sp + 32#64
    have left : (⟨p, 8, true⟩ : DataAccess) ∈ (observed s instructions[(11 : Nat)]!).2 := by
      simp [p, instructions, observed, evalAddrMode, State.readReg64, BitVec.sub_eq_add_neg]
    have right : (⟨p + 8#64, 8, true⟩ : DataAccess) ∈ (observed s instructions[(11 : Nat)]!).2 := by
      simp [p, instructions, observed, evalAddrMode, State.readReg64, BitVec.sub_eq_add_neg]
    have aligned : s.spAligned = true := grant.2 rfl
    have w0 := grant.1 _ left
    have w1 := grant.1 _ right
    change (program base).evalInst (.stp .W64 (Reg.gpr 9) (Reg.xzr) (.Offset .sp 32#64))
      (patchState s a b) = patchState ((program base).evalInst
        (.stp .W64 (Reg.gpr 9) (Reg.xzr) (.Offset .sp 32#64)) s) a b
    rw [storePair _ (patchState s a b) _ _ _ aligned (word_write s p a b w0) (word_write s _ a b w1),
      storePair _ s _ _ _ aligned w0 w1]
    change (s.setMem (((s.mem.write8 a b).write64 p (s.readReg64 (Reg.gpr 9))).write64
      (p + 8#64) (s.readReg64 (Reg.xzr)))).advancePC = _
    rw [pair_store s.mem p a _ _ b (apart safe left) (apart safe right)]
    rfl
  · let p := s.sp + 48#64
    have left : (⟨p, 8, true⟩ : DataAccess) ∈ (observed s instructions[(12 : Nat)]!).2 := by
      simp [p, instructions, observed, evalAddrMode, State.readReg64, BitVec.sub_eq_add_neg]
    have right : (⟨p + 8#64, 8, true⟩ : DataAccess) ∈ (observed s instructions[(12 : Nat)]!).2 := by
      simp [p, instructions, observed, evalAddrMode, State.readReg64, BitVec.sub_eq_add_neg]
    have aligned : s.spAligned = true := grant.2 rfl
    have w0 := grant.1 _ left
    have w1 := grant.1 _ right
    change (program base).evalInst (.stp .W64 (Reg.gpr 11) (Reg.gpr 9) (.Offset .sp 48#64))
      (patchState s a b) = patchState ((program base).evalInst
        (.stp .W64 (Reg.gpr 11) (Reg.gpr 9) (.Offset .sp 48#64)) s) a b
    rw [storePair _ (patchState s a b) _ _ _ aligned (word_write s p a b w0) (word_write s _ a b w1),
      storePair _ s _ _ _ aligned w0 w1]
    change (s.setMem (((s.mem.write8 a b).write64 p (s.readReg64 (Reg.gpr 11))).write64
      (p + 8#64) (s.readReg64 (Reg.gpr 9)))).advancePC = _
    rw [pair_store s.mem p a _ _ b (apart safe left) (apart safe right)]
    rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · let p := s.sp
    have left : (⟨p, 8, false⟩ : DataAccess) ∈ (observed s instructions[(18 : Nat)]!).2 := by
      simp [p, instructions, observed, evalAddrMode, State.readReg64]
    have right : (⟨p + 8#64, 8, false⟩ : DataAccess) ∈ (observed s instructions[(18 : Nat)]!).2 := by
      simp [p, instructions, observed, evalAddrMode, State.readReg64]
    have aligned : s.spAligned = true := grant.2 rfl
    have g0 := grant.1 _ left
    have g1 := grant.1 _ right
    have a0 := apart safe left
    have a1 := apart safe right
    change (program base).evalInst instructions[18]! (patchState s a b) =
      patchState ((program base).evalInst instructions[18]! s) a b
    rw [restore base (patchState s a b) aligned (word_read s p a b a0 g0) (word_read s _ a b a1 g1),
      restore base s aligned g0 g1]
    change ((((s.setMem (s.mem.write8 a b)).writeReg64 .sp (s.sp + 64#64)).writeReg64 .x29
      ((s.mem.write8 a b).read64 p)).writeReg64 .lr
      ((s.mem.write8 a b).read64 (p + 8#64))).advancePC = _
    rw [read64_patch _ _ _ _ (fun i hit => a0 ⟨i.val, i.isLt, hit.symm⟩),
      read64_patch _ _ _ _ (fun i hit => a1 ⟨i.val, i.isLt, hit.symm⟩)]
    rfl
  · rfl

theorem Step.patch {base : Address} {s t : State} {e : Event}
    (one : Step base s t e) {a : Address} (b : BitVec 8) (away : Spares a e) :
    Step base (patchState s a b) (patchState t a b) e := by
  cases one with
  | wrapper instruction =>
    cases instruction with
    | fetched i live pc loaded grant =>
      have outside : ¬ Span s.pc 4 a := by
        rintro ⟨j, fits, eq⟩
        exact away.1 ⟨j, fits⟩ eq.symm
      have stable := fetch_patch (base := base) (s := s) (b := b) (a := a) outside
      have replay := LocalStep.fetched (s := patchState s a b) i live pc (stable.trans loaded)
        (grantsPatch s a b _ grant away (widths s i))
      rw [observed_patch, callerPatch base s i a b grant away] at replay
      exact .wrapper replay
  | compare one =>
    exact .compare (one.patch b away)

theorem Run.patch {base : Address} {events s t} (run : Run base events s t)
    {peer : Address} (v : BitVec 8) (away : ∀ e ∈ events, Spares peer e) :
    Run base events (patchState s peer v) (patchState t peer v) := by
  induction run with
  | done => exact .done _
  | next one _ ih =>
    exact .next (one.patch v (away _ List.mem_cons_self))
      (ih fun e member => away e (List.mem_cons_of_mem _ member))

theorem Run.patches {base : Address} {events s t} (run : Run base events s t) (writes : List Peer)
    (away : ∀ w ∈ writes, ∀ e ∈ events, Spares w.1 e) :
    Run base events (applyStateWrites s writes) (applyStateWrites t writes) := by
  induction writes generalizing s t with
  | nil => exact run
  | cons w ws ih =>
    exact ih (run.patch w.2 (away w List.mem_cons_self))
      (fun x member => away x (List.mem_cons_of_mem _ member))

theorem Run.schedule {base : Address} {events s t} (run : Run base events s t)
    (slots : List (List Peer)) (size : slots.length = events.length + 1)
    (away : ∀ w ∈ slots.flatten, ∀ e ∈ events, Spares w.1 e) :
    Scheduled base slots events s (applyStateWrites t slots.flatten) := by
  induction events generalizing s t slots with
  | nil =>
    cases run
    cases slots with
    | nil => simp at size
    | cons first tail =>
      have empty : tail = [] := List.length_eq_zero_iff.mp (by simpa using size)
      subst tail
      simpa only [List.flatten_cons, List.flatten_nil, List.append_nil] using
        (Scheduled.done (base := base) s first)
  | cons event rest ih =>
    cases slots with
    | nil => simp at size
    | cons first later =>
      have firstAway : ∀ w ∈ first, ∀ e ∈ event :: rest, Spares w.1 e := by
        intro w member
        exact away w (by simp [member])
      have laterAway : ∀ w ∈ later.flatten, ∀ e ∈ rest, Spares w.1 e := by
        intro w member e eMember
        exact away w (by simp [member]) e (List.mem_cons_of_mem _ eMember)
      have replay := run.patches first firstAway
      cases replay with
      | next actual tail =>
        have laterSteps := ih tail later (by simpa using size) laterAway
        simpa only [List.flatten_cons, applyStateWrites_append] using
          (Scheduled.next first actual laterSteps)

end Libp2p.MsIs.ARM64
