import Requirements.ShellEntryARM64
import Proofs.ShellEntryARM64Steps
import Proofs.ShellEntryReference


namespace Libp2p.ShellEntry.ARM64

open Arm64
open Libp2p.VarintLength.ARM64 (StepsN write64_outside observe accessGranted ambient)

def replay (base : BitVec 64) (s : State) : List Nat → State
  | [] => s
  | i :: rest => replay base ((program base).evalInst instructions[i]! s) rest

theorem replay_append (base : BitVec 64) (s : State) (a b : List Nat) :
    replay base s (a ++ b) = replay base (replay base s a) b := by
  induction a generalizing s with
  | nil => rfl
  | cons i rest ih => exact ih _

private theorem write64_loaded {base p : BitVec 64} {m : Memory} (v : BitVec 64)
    (loaded : HasImage base m)
    (disjoint : ∀ (i : Fin 12) (j : Fin 4) (k : Fin 8),
      base + BitVec.ofNat 64 (4 * i.val) + BitVec.ofNat 64 j.val ≠ p + BitVec.ofNat 64 k.val) :
    HasImage base (m.write64 p v) := by
  intro i
  obtain ⟨aligned, executable, word⟩ := loaded i
  have cell (j : Fin 4) := write64_outside m p
    (base + BitVec.ofNat 64 (4 * i.val) + BitVec.ofNat 64 j.val) v (disjoint i j)
  have h0 := cell 0
  have h1 := cell 1
  have h2 := cell 2
  have h3 := cell 3
  change (m.write64 p v).cells (base + BitVec.ofNat 64 (4 * i.val) + 0#64) = m.cells (base + BitVec.ofNat 64 (4 * i.val) + 0#64) at h0
  change (m.write64 p v).cells (base + BitVec.ofNat 64 (4 * i.val) + 1#64) = m.cells (base + BitVec.ofNat 64 (4 * i.val) + 1#64) at h1
  change (m.write64 p v).cells (base + BitVec.ofNat 64 (4 * i.val) + 2#64) = m.cells (base + BitVec.ofNat 64 (4 * i.val) + 2#64) at h2
  change (m.write64 p v).cells (base + BitVec.ofNat 64 (4 * i.val) + 3#64) = m.cells (base + BitVec.ofNat 64 (4 * i.val) + 3#64) at h3
  simp only [BitVec.add_zero, BitVec.add_assoc] at h0 h1 h2 h3
  exact ⟨aligned, by simpa [Memory.canExec, Memory.allPerm, Memory.perm, BitVec.add_assoc, h0, h1, h2, h3] using executable,
    by simpa [Memory.read32, Memory.read8, BitVec.add_assoc, h0, h1, h2, h3] using word⟩

/-- Proof-local obligations for a concrete list of fetched instruction indices. -/
inductive Ready (base context input output : BitVec 64) : State → List Nat → Prop
  | done (s : State) : Ready base context input output s []
  | next {s : State} {i : Nat} {rest : List Nat}
      (bound : i < words.length) (loaded : HasImage base s.mem)
      (running : s.status = .Running) (pc : s.pc = base + BitVec.ofNat 64 (4 * i))
      (grant : accessGranted s instructions[i]!)
      (event : observe s instructions[i]! = eventAt base context input output i)
      (ready : Ready base context input output ((program base).evalInst instructions[i]! s) rest) :
      Ready base context input output s (i :: rest)

/-- A proved path yields a trace of actual pinned-model fetch/execute steps. -/
theorem Ready.retires {base context input output : BitVec 64} {s : State} {indices : List Nat}
    (ready : Ready base context input output s indices) :
    StepsN (program base) indices.length s (replay base s indices) := by
  induction ready with
  | done => exact .refl _
  | @next s i rest bound loaded running pc _ _ _ ih =>
    refine .step (.exec running ?_) ih
    rw [pc]
    have bound' : i < instructions.length := bound
    simpa only [getElem!_pos instructions i bound'] using fetch_instruction loaded ⟨i, bound⟩


theorem Ready.observed {base context input output : BitVec 64} {s : State} {indices : List Nat}
    (ready : Ready base context input output s indices) :
    Retires (program base) (indices.map (eventAt base context input output)) s (replay base s indices) := by
  induction ready with
  | done => exact .done _
  | @next s i rest bound loaded running pc grant event _ ih =>
    simp only [List.map_cons, replay]
    rw [← event]
    have bound' : i < instructions.length := bound
    have leaf : instructions[i]! ∈ instructions := by
      rw [getElem!_pos instructions i bound']
      exact List.getElem_mem _
    have fetched : (program base).fetchMem s.mem s.pc = some instructions[i]! := by
      rw [pc]
      simpa only [getElem!_pos instructions i bound'] using fetch_instruction loaded ⟨i, bound⟩
    exact .next (.exec running fetched leaf grant) ih

@[simp] theorem read_advance (s : State) (r : Reg) :
    s.advancePC.readReg64 r = s.readReg64 r := rfl

@[simp] theorem read_flags (s : State) (r : Reg) (flags : PState) :
    (s.setPState flags).readReg64 r = s.readReg64 r := rfl

@[simp] theorem read_write_gpr (s : State) (x y : BitVec 5) (value : BitVec 64) :
    (s.writeReg64 (.gpr x) value).readReg64 (.gpr y) =
      if x = y ∧ x ≠ 31#5 then value else s.readReg64 (.gpr y) := by
  by_cases e : x = y
  · subst y
    by_cases z : x = 31#5 <;> simp [State.readReg64, State.writeReg64, RegFile.read, RegFile.write, z]
  · have ne : y ≠ x := Ne.symm e
    by_cases z : x = 31#5 <;> simp [State.readReg64, State.writeReg64, RegFile.read, RegFile.write, e, ne, z]

@[simp] private theorem pc_advancePC (s : State)  :
    (s.advancePC ).pc = s.pc + 4#64 := by rfl

@[simp] private theorem pc_setPState (s : State) (flags : PState) :
    (s.setPState flags).pc = s.pc := by rfl

@[simp] private theorem pc_writeReg64 (s : State) (idx : BitVec 5) (v : BitVec 64) :
    (s.writeReg64 (.gpr idx) v).pc = s.pc := by rfl

@[simp] private theorem mem_advancePC (s : State)  :
    (s.advancePC ).mem = s.mem := by rfl

@[simp] private theorem mem_setPState (s : State) (flags : PState) :
    (s.setPState flags).mem = s.mem := by rfl

@[simp] private theorem mem_writeReg64 (s : State) (idx : BitVec 5) (v : BitVec 64) :
    (s.writeReg64 (.gpr idx) v).mem = s.mem := by rfl

@[simp] private theorem status_advancePC (s : State)  :
    (s.advancePC ).status = s.status := by rfl

@[simp] private theorem status_setPState (s : State) (flags : PState) :
    (s.setPState flags).status = s.status := by rfl

@[simp] private theorem status_writeReg64 (s : State) (idx : BitVec 5) (v : BitVec 64) :
    (s.writeReg64 (.gpr idx) v).status = s.status := by rfl

@[simp] private theorem pc_setPC (s : State) (pc : BitVec 64) : (s.setPC pc).pc = pc := rfl
@[simp] private theorem mem_setPC (s : State) (pc : BitVec 64) : (s.setPC pc).mem = s.mem := rfl
@[simp] private theorem status_setPC (s : State) (pc : BitVec 64) : (s.setPC pc).status = s.status := rfl
@[simp] theorem read_setPC (s : State) (pc : BitVec 64) (r : Reg) :
    (s.setPC pc).readReg64 r = s.readReg64 r := rfl
@[simp] private theorem pc_setMem (s : State) (m : Memory) : (s.setMem m).pc = s.pc := rfl
@[simp] private theorem mem_setMem (s : State) (m : Memory) : (s.setMem m).mem = m := rfl
@[simp] private theorem status_setMem (s : State) (m : Memory) : (s.setMem m).status = s.status := rfl
@[simp] theorem read_setMem (s : State) (m : Memory) (r : Reg) :
    (s.setMem m).readReg64 r = s.readReg64 r := rfl

private theorem preserve_code (base : BitVec 64) (s : State) (entry : Entry base s) (v : BitVec 64) :
    HasImage base (s.mem.write64 (s.readReg64 .x2) v) := by
  apply write64_loaded _ entry.loaded
  intro i j k
  let pos : Fin 48 := ⟨4 * i.val + j.val, by omega⟩
  have apart := Ne.symm (entry.codeSeparate k pos)
  simpa [pos, BitVec.ofNat_add, BitVec.add_assoc] using apart

@[simp] theorem load_handle (base : BitVec 64) (s : State)
    (grant : s.mem.canRead (s.readReg64 .x1) 8 = true) :
    (program base).evalInst (.ldr .W64 .X64 false .x1 (.Offset .x1 0)) s =
      (s.writeReg64 .x1 (s.mem.read64 (s.readReg64 .x1))).advancePC := by
  change (if !s.mem.canRead (s.readReg64 .x1 + 0) 8 then _ else _) = _
  simp [grant, Memory.readSized, State.writeReg]

@[simp] theorem branch_hs_compared (base : BitVec 64) (s : State) (x y d : BitVec 64) :
    (program base).evalInst (.bCond .CS d) ((s.setPState (Libp2p.VarintLength.ARM64.compareFlags x y)).advancePC) =
      (if y.toNat ≤ x.toNat then (s.setPState (Libp2p.VarintLength.ARM64.compareFlags x y)).setPC (s.pc + 4 + d)
       else (s.setPState (Libp2p.VarintLength.ARM64.compareFlags x y)).advancePC.advancePC) := by
  change (if (Libp2p.VarintLength.ARM64.compareFlags x y).c then _ else _) = _
  rw [Libp2p.VarintLength.ARM64.compare_carry]
  by_cases h : y.toNat ≤ x.toNat <;> simp [h] <;> rfl

@[simp] theorem store_output (base : BitVec 64) (s : State)
    (grant : s.mem.canWrite (s.readReg64 (.gpr 2#5)) 8 = true) :
    (program base).evalInst (.str .X64 (.gpr 5#5) (.Offset (.gpr 2#5) 0)) s =
      (s.setMem (s.mem.write64 (s.readReg64 (.gpr 2#5)) (s.readReg64 (.gpr 5#5)))).advancePC :=
  store base s _ _ (by decide) grant

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 12000000 in
theorem ready_path (base : BitVec 64) (s : State) (entry : Entry base s) :
    Ready base (s.readReg64 .x0) (s.readReg64 .x1) (s.readReg64 .x2) s (path s) := by
  have hh := entry.handleReadable
  have hc := entry.capacityReadable
  have hs := entry.strideReadable
  have he := entry.entriesReadable
  have hw := entry.outputWritable
  have pc := entry.pc
  have live := entry.running
  have code := entry.loaded
  have written := preserve_code base s entry
  change s.mem.canRead (s.readReg64 (.gpr 1)) 8 = true at hh
  change s.mem.canRead (s.readReg64 (.gpr 0) + 8) 8 = true at hc
  change s.mem.canRead (s.readReg64 (.gpr 0) + 24) 8 = true at hs
  change s.mem.canRead (s.readReg64 (.gpr 0) + 88) 8 = true at he
  change s.mem.canWrite (s.readReg64 (.gpr 2)) 8 = true at hw
  change ∀ v, HasImage base (s.mem.write64 (s.readReg64 (.gpr 2)) v) at written
  unfold path
  split
  all_goals try simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append]
  all_goals repeat' first | apply Ready.next (by decide) | exact Ready.done _
  all_goals try simp only [instructions, List.getElem!_cons_zero, List.getElem!_cons_succ]
  all_goals try simp only [Reg.x1, load_handle base s hh]
  all_goals simp_all (config := { maxSteps := 200000 }) [params, handle, Reg.x0, Reg.x1,
    Reg.x2, Reg.x3, Reg.x4, Reg.x5, BitVec.add_assoc, observe, accessGranted, evalAddrMode, eventAt, load,
    load_handle, Nat.le_of_not_gt]
  all_goals rename_i branch
  all_goals have noBranch := Nat.not_le.mpr branch
  all_goals simp only [if_neg noBranch]
  all_goals simp_all [load, store_output, BitVec.add_assoc]

def finalState (base : BitVec 64) (s : State) : State :=
  replay base s (path s)

theorem actual_steps (base : BitVec 64) (s : State) (entry : Entry base s) :
    StepsN (program base) (path s).length s (finalState base s) :=
  (ready_path base s entry).retires

theorem observed_steps (base : BitVec 64) (s : State) (entry : Entry base s) :
    Retires (program base) (callTrace base s) s (finalState base s) :=
  (ready_path base s entry).observed

theorem path_bounded (s : State) : (path s).length ≤ 12 := by
  unfold path
  split <;> decide

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 12000000 in
theorem refinement (base : BitVec 64) (s : State) (entry : Entry base s) :
    let f := finalState base s
    f.readReg64 .x0 = 0#64 ∧ f.mem = referenceMemory s ∧
      f.pc = s.readReg64 .lr ∧ f.status = .Running ∧ f.sp = s.sp := by
  have hh := entry.handleReadable
  have hc := entry.capacityReadable
  have hs := entry.strideReadable
  have he := entry.entriesReadable
  have hw := entry.outputWritable
  have pc := entry.pc
  have live := entry.running
  change s.mem.canRead (s.readReg64 (.gpr 1)) 8 = true at hh
  change s.mem.canRead (s.readReg64 (.gpr 0) + 8) 8 = true at hc
  change s.mem.canRead (s.readReg64 (.gpr 0) + 24) 8 = true at hs
  change s.mem.canRead (s.readReg64 (.gpr 0) + 88) 8 = true at he
  change s.mem.canWrite (s.readReg64 (.gpr 2)) 8 = true at hw
  have strideStored := entry.strideStored
  have entriesStored := entry.entriesStored
  have packed := packedOffset_eq (params s) (handle s)
  have branch := fun (h : ¬index (handle s) < (params s).capacity.toNat) => Nat.le_of_not_gt h
  have fall := fun (h : index (handle s) < (params s).capacity.toNat) => Nat.not_le.mpr h
  unfold finalState path
  split <;> rename_i present
  · have taken : ¬(s.mem.read64 (s.readReg64 (.gpr 0) + 8)).toNat ≤
        index (s.mem.read64 (s.readReg64 (.gpr 1))) := fall present
    simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append]
    simp only [replay, instructions, List.getElem!_cons_zero, List.getElem!_cons_succ, Reg.x1,
      load_handle base s hh]
    simp_all (config := {maxSteps := 200000}) [Reg.x0, Reg.x1, Reg.x2, Reg.x3, Reg.x4, Reg.x5, Reg.lr,
      load, store_output, hh, hc, he, hs, hw, pc, live, if_neg taken]
    simp only [if_neg (Nat.not_le.mpr taken)]
    simp_all [load, store_output, Reg.x0, Reg.x1, Reg.x2, Reg.x3, Reg.x4, Reg.x5, Reg.lr]
    refine ⟨?_, rfl⟩
    unfold referenceMemory output
    apply congrArg (s.mem.write64 (s.readReg64 .x2))
    rw [mask_word, ← packed]
    exact (if_pos present).symm
  · have taken : (s.mem.read64 (s.readReg64 (.gpr 0) + 8)).toNat ≤
        index (s.mem.read64 (s.readReg64 (.gpr 1))) := branch present
    simp only [replay, instructions, List.getElem!_cons_zero, List.getElem!_cons_succ, Reg.x1,
      load_handle base s hh]
    simp_all (config := {maxSteps := 200000}) [Reg.x0, Reg.x1, Reg.x2, Reg.x3, Reg.x4, Reg.x5, Reg.lr,
      load, store_output, hh, hc, hw, pc, live, taken]
    refine ⟨?_, rfl⟩
    unfold referenceMemory output
    rw [reference_absent (params s) (handle s) branch]
    rfl

set_option linter.unusedSimpArgs false in
theorem step_deterministic (base : BitVec 64) {s left right : State}
    (a : Step (program base) s left) (b : Step (program base) s right) : left = right := by
  have noHooks (pc : BitVec 64) : (program base).externAt? pc = none := rfl
  cases a <;> cases b <;> simp_all [noHooks]

theorem steps_deterministic (base : BitVec 64) {n : Nat} {s left right : State}
    (a : StepsN (program base) n s left) (b : StepsN (program base) n s right) :
    left = right := by
  induction a generalizing right with
  | refl => cases b; rfl
  | step one rest ih =>
    cases b with
    | step other tail =>
      have same := step_deterministic base one other
      subst same
      exact ih tail

end Libp2p.ShellEntry.ARM64
