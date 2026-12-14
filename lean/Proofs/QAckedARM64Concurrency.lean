import Proofs.QAckedARM64Properties
import Proofs.QStreamOfARM64Concurrency

namespace Libp2p.QAcked.ARM64

open Arm64
open MplexHeader (Span)
open MplexHeader.ARM64.Memory (Agree)
open VarintLength.ARM64 (patchState applyStateWrites applyStateWrites_append
  read64_patch write64_commute_patch write8_allPerm)

variable [placement : Placement]

set_option linter.unusedSimpArgs false
set_option maxRecDepth 8000
set_option maxHeartbeats 3600000

omit placement in
private theorem data_agree (s : State) (p a : Val) (n : Nat) (b : BitVec 8)
    (avoid : ¬ Span p n a) : Agree (patchState s a b).mem s.mem p n := by
  intro q member
  have other : q ≠ a := fun eq => avoid (eq ▸ member)
  simp [patchState, State.setMem, Memory.write8, other]

private theorem fetch_patch {base : Val} {s : State} {a : Val} {b : BitVec 8}
    (away : ¬ Span s.pc 4 a) :
    (program base).fetchMem (patchState s a b).mem (patchState s a b).pc =
      (program base).fetchMem s.mem s.pc := by
  have agree := data_agree s s.pc a 4 b away
  change (program base).fetchMem (patchState s a b).mem s.pc = _
  unfold Program.fetchMem
  rw [agree.canExec, agree.read32]

omit placement in
private theorem address_patch (s : State) (a : Val) (b : BitVec 8) (mode : AddrMode) :
    evalAddrMode (patchState s a b) mode = evalAddrMode s mode := by
  cases mode <;> rfl

omit placement in
private theorem aligned_patch (s : State) (a : Val) (b : BitVec 8) (mode : AddrMode) :
    checkAddrSPAligned (patchState s a b) mode = checkAddrSPAligned s mode := by
  cases mode <;> rfl

omit placement in
private theorem observed_patch (s : State) (a : Val) (b : BitVec 8) (inst : Instr) :
    observed (patchState s a b) inst = observed s inst := by
  cases inst <;> try rfl
  all_goals simp only [observed, address_patch]; try rfl

omit placement in
private theorem grants_patch (s : State) (a : Val) (b : BitVec 8) (inst : Instr)
    (grant : granted s inst) (safe : PeerSafe (observed s inst) a) :
    granted (patchState s a b) inst := by
  constructor
  · intro p n w member
    rw [observed_patch] at member
    have allowed := grant.1 p n w member
    cases w
    · exact (data_agree s p a n b (safe.2 p n false member)).canRead.trans allowed
    · exact (write8_allPerm _ _ _ _ _ _).trans allowed
  · cases inst <;> try exact grant.2
    all_goals split <;> exact grant.2

omit placement in
private theorem read_patch (s : State) (p a : Val) (b : BitVec 8)
    (away : ¬ Span p 8 a) :
    (patchState s a b).mem.read64 p = s.mem.read64 p :=
  (data_agree s p a 8 b away).read64

omit placement in
private theorem read_permission (s : State) (p a : Val) (b : BitVec 8)
    (away : ¬ Span p 8 a) :
    (patchState s a b).mem.canRead p 8 = s.mem.canRead p 8 :=
  (data_agree s p a 8 b away).canRead

omit placement in
private theorem write_permission (s : State) (p a : Val) (b : BitVec 8) :
    (patchState s a b).mem.canWrite p 8 = s.mem.canWrite p 8 :=
  (write8_allPerm _ _ _ _ _ _)

omit placement in
private theorem write_patch (m : Memory) (p a value : Val) (byte : BitVec 8)
    (away : ¬ Span p 8 a) :
    (m.write8 a byte).write64 p value = (m.write64 p value).write8 a byte :=
  write64_commute_patch _ _ _ _ _ (fun i eq => away ⟨i.val, i.isLt, eq⟩)

private theorem ldp_patch (base : Val) (s : State) (a : Val) (b : BitVec 8)
    (r1 r2 : Reg) (mode : AddrMode)
    (safe : PeerSafe (observed s (.ldp .W64 false r1 r2 mode)) a) :
    (program base).evalInst (.ldp .W64 false r1 r2 mode) (patchState s a b) =
      patchState ((program base).evalInst (.ldp .W64 false r1 r2 mode) s) a b := by
  generalize evaluated : evalAddrMode s mode = pair
  obtain ⟨ea, wb⟩ := pair
  have same := address_patch s a b mode
  rw [evaluated] at same
  have avoid0 : ¬ Span ea 8 a := safe.2 _ 8 false (by simp [observed, evaluated])
  have avoid1 : ¬ Span (ea + 8#64) 8 a := safe.2 _ 8 false (by simp [observed, evaluated])
  simp only [Program.evalInst, execInstWithSvc, execLdp, same, evaluated,
    aligned_patch, MemWidth.bytes, Memory.readSized,
    read_permission s ea a b avoid0, read_permission s (ea + 8#64) a b avoid1,
    read_patch s ea a b avoid0, read_patch s (ea + 8#64) a b avoid1, Bool.false_eq_true, if_false]
  split
  · rfl
  · split
    · rfl
    · cases wb with
      | none => cases r1 <;> cases r2 <;> rfl
      | some pair => obtain ⟨reg, address⟩ := pair; cases reg <;> cases r1 <;> cases r2 <;> rfl

omit placement in
private theorem register_patch (s : State) (a : Val) (b : BitVec 8) (reg : Reg) :
    (patchState s a b).readReg64 reg = s.readReg64 reg := by
  cases reg <;> rfl

private theorem stp_patch (base : Val) (s : State) (a : Val) (b : BitVec 8)
    (r1 r2 : Reg) (mode : AddrMode)
    (safe : PeerSafe (observed s (.stp .W64 r1 r2 mode)) a) :
    (program base).evalInst (.stp .W64 r1 r2 mode) (patchState s a b) =
      patchState ((program base).evalInst (.stp .W64 r1 r2 mode) s) a b := by
  generalize evaluated : evalAddrMode s mode = pair
  obtain ⟨ea, wb⟩ := pair
  have same := address_patch s a b mode
  rw [evaluated] at same
  have avoid0 : ¬ Span ea 8 a := safe.2 _ 8 true (by simp [observed, evaluated])
  have avoid1 : ¬ Span (ea + 8#64) 8 a := safe.2 _ 8 true (by simp [observed, evaluated])
  simp only [Program.evalInst, execInstWithSvc, execStp, same, evaluated,
    aligned_patch, MemWidth.bytes, Memory.writeSized, write_permission, register_patch]
  split
  · rfl
  · split
    · rfl
    · have mem :
          (((patchState s a b).mem.write64 ea (s.readReg64 r1)).write64 (ea + 8#64)
            (s.readReg64 r2)) =
          (((s.mem.write64 ea (s.readReg64 r1)).write64 (ea + 8#64)
            (s.readReg64 r2)).write8 a b) := by
          change (((s.mem.write8 a b).write64 ea _).write64 (ea + 8#64) _) = _
          rw [write_patch _ ea a _ b avoid0, write_patch _ (ea + 8#64) a _ b avoid1]
      cases wb with
      | none =>
        change (s.setMem (((patchState s a b).mem.write64 ea _).write64 (ea + 8#64) _)).advancePC = _
        rw [mem]
        rfl
      | some pair =>
        obtain ⟨reg, address⟩ := pair
        change ((s.setMem (((patchState s a b).mem.write64 ea _).write64 (ea + 8#64) _)).writeReg64 reg address).advancePC = _
        rw [mem]
        cases reg <;> rfl

private theorem ldr_patch (base : Val) (s : State) (a : Val) (b : BitVec 8)
    (r : Reg) (mode : AddrMode)
    (safe : PeerSafe (observed s (.ldr .W64 .X64 false r mode)) a) :
    (program base).evalInst (.ldr .W64 .X64 false r mode) (patchState s a b) =
      patchState ((program base).evalInst (.ldr .W64 .X64 false r mode) s) a b := by
  generalize evaluated : evalAddrMode s mode = pair
  obtain ⟨ea, wb⟩ := pair
  have same := address_patch s a b mode
  rw [evaluated] at same
  have avoid : ¬ Span ea 8 a := safe.2 _ 8 false (by simp [observed, evaluated])
  simp only [Program.evalInst, execInstWithSvc, execLdr, same, evaluated, aligned_patch,
    MemWidth.bytes, Memory.readSized, read_permission s ea a b avoid, read_patch s ea a b avoid]
  split
  · rfl
  · split
    · rfl
    · cases wb with
      | none => cases r <;> rfl
      | some pair => obtain ⟨reg, address⟩ := pair; cases reg <;> cases r <;> rfl

private theorem str_patch (base : Val) (s : State) (a : Val) (b : BitVec 8)
    (r : Reg) (mode : AddrMode)
    (safe : PeerSafe (observed s (.str .X64 r mode)) a) :
    (program base).evalInst (.str .X64 r mode) (patchState s a b) =
      patchState ((program base).evalInst (.str .X64 r mode) s) a b := by
  generalize evaluated : evalAddrMode s mode = pair
  obtain ⟨ea, wb⟩ := pair
  have same := address_patch s a b mode
  rw [evaluated] at same
  have avoid : ¬ Span ea 8 a := safe.2 _ 8 true (by simp [observed, evaluated])
  simp only [Program.evalInst, execInstWithSvc, execStr, same, evaluated, aligned_patch,
    MemWidth.bytes, Memory.writeSized, write_permission, register_patch]
  split
  · rfl
  · split
    · rfl
    · have mem : (patchState s a b).mem.write64 ea (s.readReg64 r) =
          (s.mem.write64 ea (s.readReg64 r)).write8 a b := write_patch _ _ _ _ _ avoid
      cases wb with
      | none =>
        change (s.setMem ((patchState s a b).mem.write64 ea _)).advancePC = _
        rw [mem]
        rfl
      | some pair =>
        obtain ⟨reg, address⟩ := pair
        change ((s.setMem ((patchState s a b).mem.write64 ea _)).writeReg64 reg address).advancePC = _
        rw [mem]
        cases reg <;> rfl


private theorem instruction_patch (base : Val) (s : State) (i : Fin 32)
    (a : Val) (b : BitVec 8) (safe : PeerSafe (observed s instructions[i.val]!) a) :
    (program base).evalInst instructions[i.val]! (patchState s a b) =
      patchState ((program base).evalInst instructions[i.val]! s) a b := by
  have sites : ∀ j : Fin 32, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 ∨ j = 16 ∨ j = 17 ∨ j = 18 ∨ j = 19 ∨ j = 20 ∨ j = 21 ∨ j = 22 ∨ j = 23 ∨ j = 24 ∨ j = 25 ∨ j = 26 ∨ j = 27 ∨ j = 28 ∨ j = 29 ∨ j = 30 ∨ j = 31 := by decide +kernel
  rcases sites i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | exact stp_patch base s a b _ _ _ safe
          | exact ldp_patch base s a b _ _ _ safe
          | exact ldr_patch base s a b _ _ safe
          | exact str_patch base s a b _ _ safe
          | rfl
          | skip
  change (if s.readReg64 .x0 == 0#64 then (patchState s a b).setPC (s.pc + 32#64)
    else (patchState s a b).advancePC) = patchState
      (if s.readReg64 .x0 == 0#64 then s.setPC (s.pc + 32#64) else s.advancePC) a b
  split <;> rfl

theorem Step.patch {base : Val} {s t : State} {event : Access}
    (h : Step base s t event) (a : Val) (b : BitVec 8) (safe : PeerSafe event a) :
    Step base (patchState s a b) (patchState t a b) event := by
  cases h with
  | caller i running pc found grant =>
    have away : ¬ Span s.pc 4 a := safe.1
    have moved := Step.caller (s := patchState s a b) i running pc ((fetch_patch (base := base) away).trans found)
      (grants_patch s a b _ grant safe)
    rw [instruction_patch base s i a b safe, observed_patch] at moved
    exact moved
  | callee inside step =>
    refine .callee inside (QStreamOf.ARM64.observed_patch step a b ?_ ?_)
    · intro i hit
      exact safe.1 ⟨i.val, i.isLt, hit.symm⟩
    · intro direction p n seen i hit
      apply safe.2 p n direction ?_ ⟨i.val, i.isLt, hit.symm⟩
      simp [leafAccess, seen]

theorem Retires.patch {base : BitVec 64} {s t : State} {events : List Access}
    (run : Retires base events s t) (a : BitVec 64) (b : BitVec 8)
    (safe : ∀ e ∈ events, PeerSafe e a) :
    Retires base events (patchState s a b) (patchState t a b) := by
  induction run with
  | done => exact .done _
  | next edge _ ih =>
    exact .next (edge.patch a b (safe _ List.mem_cons_self))
      (ih (fun e mem => safe e (List.mem_cons_of_mem _ mem)))

theorem Retires.patches {base : BitVec 64} {s t : State} {events : List Access}
    (run : Retires base events s t) (writes : List PeerWrite)
    (safe : ∀ w ∈ writes, ∀ e ∈ events, PeerSafe e w.1) :
    Retires base events (applyStateWrites s writes) (applyStateWrites t writes) := by
  induction writes generalizing s t with
  | nil => exact run
  | cons w rest ih =>
    exact ih (run.patch w.1 w.2 (safe w List.mem_cons_self))
      (fun k mem => safe k (List.mem_cons_of_mem _ mem))

theorem Retires.schedule {base : BitVec 64} {s t : State} {events : List Access}
    (run : Retires base events s t) (slots : List (List PeerWrite))
    (length : slots.length = events.length + 1)
    (allowed : ∀ w ∈ slots.flatten, ∀ e ∈ events, PeerSafe e w.1) :
    Interleaves base s events slots (applyStateWrites t slots.flatten) := by
  induction events generalizing s t slots with
  | nil =>
    cases run
    cases slots with
    | nil => simp at length
    | cons trailing rest =>
      have empty : rest = [] := List.length_eq_zero_iff.mp (by simpa using length)
      subst rest
      simpa using Interleaves.done (base := base) _ trailing
  | cons e tail ih =>
    cases slots with
    | nil => simp at length
    | cons first rest =>
      have batch : ∀ w ∈ first, ∀ e' ∈ e :: tail, PeerSafe e' w.1 :=
        fun w hw e' hs => allowed w (by simp [hw]) e' hs
      have patches := run.patches first batch
      cases patches with
      | next step remaining =>
        rw [List.flatten_cons, applyStateWrites_append]
        exact .cpu step (ih remaining rest (by simpa using length) (fun w hw e' hs =>
          allowed w (by simp [hw]) e' (List.mem_cons_of_mem _ hs)))

end Libp2p.QAcked.ARM64
