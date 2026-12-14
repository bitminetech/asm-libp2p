import Proofs.VarintLengthARM64Concurrency
import Requirements.ShellLayoutARM64
import Proofs.ShellLayoutARM64Steps

namespace Libp2p.ShellLayout.ARM64

open Arm64
open Libp2p.VarintLength.ARM64 (StepsN write64_outside observe accessGranted ambient)

def replay (base : BitVec 64) (s : State) : List Nat → State
  | [] => s
  | i :: rest => replay base ((program base).evalInst instructions[i]! s) rest

private theorem read_input (base : BitVec 64) (s : State) (entry : Entry base s) :
    replay base s [0, 1] =
      ((s.writeReg64 .x2 (params s).capacity).advancePC.writeReg64 .x3 (params s).buffer).advancePC := by
  have grant₀ : s.mem.canRead (s.readReg64 .x0 + 0) 8 = true := by
    simpa using entry.capacityReadable
  have grant₁ : let t := (s.writeReg64 .x2 (params s).capacity).advancePC
    t.mem.canRead (t.readReg64 .x0 + 8) 8 = true := by
    exact entry.bufferReadable
  change (program base).evalInst (.ldr .W64 .X64 false .x3 (.Offset .x0 8))
    ((program base).evalInst (.ldr .W64 .X64 false .x2 (.Offset .x0 0)) s) = _
  rw [load _ _ _ _ grant₀]
  have first : s.mem.read64 (s.readReg64 .x0 + 0) = (params s).capacity := by simp [params]
  rw [first, load _ _ _ _ grant₁]
  rfl

theorem replay_append (base : BitVec 64) (s : State) (a b : List Nat) :
    replay base s (a ++ b) = replay base (replay base s a) b := by
  induction a generalizing s with
  | nil => rfl
  | cons i rest ih => exact ih _

private theorem write64_loaded {base p : BitVec 64} {m : Memory} (v : BitVec 64)
    (loaded : HasImage base m)
    (disjoint : ∀ (i : Fin 30) (j : Fin 4) (k : Fin 8),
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
inductive Ready (base input output : BitVec 64) : State → List Nat → Prop
  | done (s : State) : Ready base input output s []
  | next {s : State} {i : Nat} {rest : List Nat}
      (bound : i < words.length) (loaded : HasImage base s.mem)
      (running : s.status = .Running) (pc : s.pc = base + BitVec.ofNat 64 (4 * i))
      (grant : accessGranted s instructions[i]!)
      (event : observe s instructions[i]! = eventAt base input output i)
      (ready : Ready base input output ((program base).evalInst instructions[i]! s) rest) :
      Ready base input output s (i :: rest)

/-- A proved path yields a trace of actual pinned-model fetch/execute steps. -/
theorem Ready.retires {base input output : BitVec 64} {s : State} {indices : List Nat}
    (ready : Ready base input output s indices) :
    StepsN (program base) indices.length s (replay base s indices) := by
  induction ready with
  | done => exact .refl _
  | @next s i rest bound loaded running pc _ _ _ ih =>
    refine .step (.exec running ?_) ih
    rw [pc]
    have bound' : i < instructions.length := bound
    simpa only [getElem!_pos instructions i bound'] using fetch_instruction loaded ⟨i, bound⟩


theorem Ready.observed {base input output : BitVec 64} {s : State} {indices : List Nat}
    (ready : Ready base input output s indices) :
    Retires (program base) (indices.map (eventAt base input output)) s (replay base s indices) := by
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

@[simp] private theorem read_advance (s : State) (r : Reg) :
    s.advancePC.readReg64 r = s.readReg64 r := rfl

@[simp] private theorem read_flags (s : State) (r : Reg) (flags : PState) :
    (s.setPState flags).readReg64 r = s.readReg64 r := rfl

@[simp] private theorem read_write_gpr (s : State) (x y : BitVec 5) (value : BitVec 64) :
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

private theorem compute (base : BitVec 64) (s : State) (entry : Entry base s)
    (nz : (params s).capacity ≠ 0#64) (cap : ¬ 65536 < (params s).capacity.toNat)
    (lo : ¬ (params s).buffer.toNat < 4096) (hi : ¬ 1073741824 < (params s).buffer.toNat) :
    let f := replay base s (List.range 20)
    f.pc = base + 80 ∧ f.mem = s.mem ∧ f.status = s.status ∧
    f.readReg64 .x7 = packedSize (params s) ∧ f.readReg64 .x1 = s.readReg64 .x1 := by
  rw [show List.range 20 = [0, 1] ++ [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19] by decide,
    replay_append, read_input base s entry]
  simp (config := { maxSteps := 200000 }) [replay, instructions, nz, cap, lo, hi, packedSize,
    Reg.x1, Reg.x2, Reg.x3, Reg.x4, Reg.x5, Reg.x6, Reg.x7, Reg.x9,
    entry.pc, BitVec.add_assoc, BitVec.add_comm 24#64, BitVec.add_comm 32#64]



@[simp] private theorem pc_setPC (s : State) (pc : BitVec 64) : (s.setPC pc).pc = pc := rfl
@[simp] private theorem mem_setPC (s : State) (pc : BitVec 64) : (s.setPC pc).mem = s.mem := rfl
@[simp] private theorem status_setPC (s : State) (pc : BitVec 64) : (s.setPC pc).status = s.status := rfl
@[simp] private theorem read_setPC (s : State) (pc : BitVec 64) (r : Reg) :
    (s.setPC pc).readReg64 r = s.readReg64 r := rfl
@[simp] private theorem pc_setMem (s : State) (m : Memory) : (s.setMem m).pc = s.pc := rfl
@[simp] private theorem mem_setMem (s : State) (m : Memory) : (s.setMem m).mem = m := rfl
@[simp] private theorem status_setMem (s : State) (m : Memory) : (s.setMem m).status = s.status := rfl
@[simp] private theorem read_setMem (s : State) (m : Memory) (r : Reg) :
    (s.setMem m).readReg64 r = s.readReg64 r := rfl

@[simp] private theorem load_capacity (base : BitVec 64) (s : State)
    (grant : s.mem.canRead (s.readReg64 .x0) 8 = true) :
    (program base).evalInst instructions[0]! s =
      (s.writeReg64 .x2 (s.mem.read64 (s.readReg64 .x0))).advancePC := by
  exact (load base s .x2 0 (by simpa using grant)).trans (by simp)

theorem field_inside {base a : BitVec 64} (h : Field base a) (i : Fin 8) :
    ∃ j : Fin 48, a + BitVec.ofNat 64 i.val = base + BitVec.ofNat 64 j.val := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨⟨i.val,by omega⟩,rfl⟩
  · exact ⟨⟨8+i.val,by omega⟩,by simp [BitVec.ofNat_add,BitVec.add_assoc]⟩
  · exact ⟨⟨16+i.val,by omega⟩,by simp [BitVec.ofNat_add,BitVec.add_assoc]⟩
  · exact ⟨⟨24+i.val,by omega⟩,by simp [BitVec.ofNat_add,BitVec.add_assoc]⟩
  · exact ⟨⟨32+i.val,by omega⟩,by simp [BitVec.ofNat_add,BitVec.add_assoc]⟩
  · exact ⟨⟨40+i.val,by omega⟩,by simp [BitVec.ofNat_add,BitVec.add_assoc]⟩

theorem field_outside (m : Memory) {base a : BitVec 64} (h : Field base a) (v addr : BitVec 64)
    (away : ∀ j : Fin 48, addr ≠ base + BitVec.ofNat 64 j.val) :
    (m.write64 a v).cells addr = m.cells addr := by
  apply write64_outside
  intro i
  obtain ⟨j,eq⟩ := field_inside h i
  rw [eq]
  exact away j

@[simp] private theorem stillWritable (m : Memory) (a v b : BitVec 64) :
    (m.write64 a v).canWrite b 8 = m.canWrite b 8 := by
  simp only [Memory.canWrite, Memory.write64, VarintLength.ARM64.write8_allPerm]

private theorem preserve_code (base : BitVec 64) (s : State) (entry : Entry base s)
    {a : BitVec 64} (h : Field (s.readReg64 .x1) a) (m : Memory) (v : BitVec 64) (loaded : HasImage base m) :
    HasImage base (m.write64 a v) := by
  apply write64_loaded _ loaded
  intro i j k
  obtain ⟨l,eq⟩ := field_inside h k
  rw [eq]
  let pos : Fin 120 := ⟨4 * i.val + j.val, by omega⟩
  have apart := Ne.symm (entry.codeSeparate l pos)
  simpa [pos, BitVec.ofNat_add, BitVec.add_assoc] using apart

private theorem if_lt_swap {α : Type} (a b : Nat) (yes no : α) :
    (if a < b then yes else no) = (if b ≤ a then no else yes) := by
  by_cases h : a < b
  · simp [h, Nat.not_le.mpr h]
  · simp [h, Nat.le_of_not_gt h]

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 3000000 in
/-- Valid and invalid configurations both produce loaded, running instruction paths. -/
theorem ready_path (base : BitVec 64) (s : State) (entry : Entry base s) :
    Ready base (s.readReg64 .x0) (s.readReg64 .x1) s (path (params s)) := by
  have h0 := entry.capacityReadable
  have h1 := entry.bufferReadable
  have grant0 : s.mem.canWrite (s.readReg64 (.gpr 1)) 8 = true := by simpa using entry.outputWritable 0
  have grant1 : s.mem.canWrite (s.readReg64 (.gpr 1) + 8#64) 8 = true := by simpa using entry.outputWritable 1
  have grant2 : s.mem.canWrite (s.readReg64 (.gpr 1) + 16#64) 8 = true := by simpa using entry.outputWritable 2
  have grant3 : s.mem.canWrite (s.readReg64 (.gpr 1) + 24#64) 8 = true := by simpa using entry.outputWritable 3
  have grant4 : s.mem.canWrite (s.readReg64 (.gpr 1) + 32#64) 8 = true := by simpa using entry.outputWritable 4
  have grant5 : s.mem.canWrite (s.readReg64 (.gpr 1) + 40#64) 8 = true := by simpa using entry.outputWritable 5
  have pc := entry.pc
  have live := entry.running
  have code := entry.loaded
  have written0 := preserve_code base s entry (a := (s.readReg64 (.gpr 1))) (by simp [Field,Reg.x1])
  have written1 := preserve_code base s entry (a := (s.readReg64 (.gpr 1) + 8#64)) (by simp [Field,Reg.x1])
  have written2 := preserve_code base s entry (a := (s.readReg64 (.gpr 1) + 16#64)) (by simp [Field,Reg.x1])
  have written3 := preserve_code base s entry (a := (s.readReg64 (.gpr 1) + 24#64)) (by simp [Field,Reg.x1])
  have written4 := preserve_code base s entry (a := (s.readReg64 (.gpr 1) + 32#64)) (by simp [Field,Reg.x1])
  have written5 := preserve_code base s entry (a := (s.readReg64 (.gpr 1) + 40#64)) (by simp [Field,Reg.x1])
  change s.mem.canRead (s.readReg64 (.gpr 0)) 8 = true at h0
  change s.mem.canRead (s.readReg64 (.gpr 0) + 8) 8 = true at h1
  unfold path
  split <;> (try split) <;> (try split) <;> (try split)
  all_goals try simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append]
  all_goals repeat' first | apply Ready.next (by decide) | exact Ready.done _
  all_goals try simp only [load_capacity _ _ h0]
  all_goals try simp only [instructions, List.getElem!_cons_zero, List.getElem!_cons_succ]
  all_goals simp_all (config := { maxSteps := 200000 }) [params, Reg.x0, Reg.x1,
    Reg.x2, Reg.x3, Reg.x4, Reg.x5, Reg.x6, Reg.x7, Reg.x9, BitVec.add_assoc, if_lt_swap,
    observe, accessGranted, eventAt, evalAddrMode]
  all_goals repeat' first | (with_reducible apply written5) | (with_reducible apply written4) | (with_reducible apply written3) | (with_reducible apply written2) | (with_reducible apply written1) | (with_reducible apply written0) | (with_reducible exact code)

/-- The final state reached by the path constructed from the two public words. -/
def finalState (base : BitVec 64) (s : State) : State :=
  replay base s (path (params s))

theorem actual_steps (base : BitVec 64) (s : State) (entry : Entry base s) :
    StepsN (program base) (path (params s)).length s (finalState base s) :=
  (ready_path base s entry).retires

theorem observed_steps (base : BitVec 64) (s : State) (entry : Entry base s) :
    Retires (program base) (callTrace base s) s (finalState base s) :=
  (ready_path base s entry).observed

theorem path_bounded (p : Params) : (path p).length ≤ 28 := by
  unfold path
  split <;> (try split) <;> (try split) <;> (try split) <;> decide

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

private theorem replay_input_prefix (base : BitVec 64) (s : State) (tail : List Nat)
    (entry : Entry base s) :
    replay base s (0 :: 1 :: tail) =
      replay base ((s.writeReg64 .x2 (params s).capacity).advancePC.writeReg64 .x3 (params s).buffer).advancePC tail := by
  rw [show 0 :: 1 :: tail = [0, 1] ++ tail by rfl, replay_append, read_input base s entry]

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 22000000 in
/-- Reference behavior, exact memory effect and return boundary for the ARM64 leaf. -/
theorem refinement (base : BitVec 64) (s : State) (entry : Entry base s) :
    let final := finalState base s
    final.readReg64 .x0 = (reference (params s)).status ∧
    final.mem = referenceMemory s ∧ final.pc = s.readReg64 .lr ∧ final.status = s.status := by
  have grant0 : s.mem.canWrite (s.readReg64 (.gpr 1)) 8 = true := by simpa using entry.outputWritable 0
  have grant1 : s.mem.canWrite (s.readReg64 (.gpr 1) + 8#64) 8 = true := by simpa using entry.outputWritable 1
  have grant2 : s.mem.canWrite (s.readReg64 (.gpr 1) + 16#64) 8 = true := by simpa using entry.outputWritable 2
  have grant3 : s.mem.canWrite (s.readReg64 (.gpr 1) + 24#64) 8 = true := by simpa using entry.outputWritable 3
  have grant4 : s.mem.canWrite (s.readReg64 (.gpr 1) + 32#64) 8 = true := by simpa using entry.outputWritable 4
  have grant5 : s.mem.canWrite (s.readReg64 (.gpr 1) + 40#64) 8 = true := by simpa using entry.outputWritable 5
  have readable := read_input base s entry
  have unfold_success : List.range 28 =
      [0, 1] ++ [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27] := by decide
  have unfold_high : List.range 12 ++ [28, 29] =
      [0, 1] ++ [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 28, 29] := by decide
  unfold finalState path referenceMemory reference
  split <;> (try split) <;> (try split) <;> (try split)
  all_goals
    first | rw [unfold_success] | rw [unfold_high] | skip
    first
    | rw [replay_append, readable]
    | rw [show replay base s (0 :: 1 :: _) = replay base (replay base s [0, 1]) _ by rfl, readable]
    simp_all [replay, instructions, ShellSize.Result.status, Reg.x0, Reg.x1, Reg.x2, Reg.x3, Reg.x4,
      Reg.x5, Reg.x6, Reg.x7, Reg.x9, Reg.lr, BitVec.add_assoc, if_lt_swap, valid_iff, writeLayout, rounded, stride, pollOffset, entriesOffset]
  have matching : packedSize (params s) = BitVec.ofNat 64 (contextBytes (params s).capacity.toNat (params s).buffer.toNat) := by
    apply packedSize_eq
    rw [valid_iff]
    exact ⟨by assumption, by omega, by omega, by omega⟩
  simp [packedSize, BitVec.add_assoc, BitVec.add_comm 24#64, BitVec.add_comm 32#64] at matching
  simp [Reg.x0, Reg.x1, Reg.lr, BitVec.add_assoc, BitVec.add_comm 24#64, BitVec.add_comm 32#64, matching, BitVec.add_comm 264#64]

@[simp] private theorem sp_setMem (s : State) (memory : Memory) :
    (s.setMem memory).sp = s.sp := rfl
@[simp] private theorem sp_advance (s : State) : s.advancePC.sp = s.sp := rfl
@[simp] private theorem sp_setPC (s : State) (pc : BitVec 64) : (s.setPC pc).sp = s.sp := rfl
@[simp] private theorem sp_setPState (s : State) (flags : PState) :
    (s.setPState flags).sp = s.sp := rfl
@[simp] private theorem sp_writeGPR (s : State) (i : BitVec 5) (word : BitVec 64) :
    (s.writeReg64 (.gpr i) word).sp = s.sp := rfl

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 18000000 in
/-- Only the instruction's declared scratch registers and condition flags may change. -/
theorem register_frame (base : BitVec 64) (s : State) (entry : Entry base s)
    (i : BitVec 5) (untouched : i ∉ [0#5, 2#5, 3#5, 4#5, 5#5, 6#5, 7#5, 9#5]) :
    let final := finalState base s
    final.sp = s.sp ∧ final.readReg64 (.gpr i) = s.readReg64 (.gpr i) := by
  have grant0 : s.mem.canWrite (s.readReg64 (.gpr 1)) 8 = true := by simpa using entry.outputWritable 0
  have grant1 : s.mem.canWrite (s.readReg64 (.gpr 1) + 8#64) 8 = true := by simpa using entry.outputWritable 1
  have grant2 : s.mem.canWrite (s.readReg64 (.gpr 1) + 16#64) 8 = true := by simpa using entry.outputWritable 2
  have grant3 : s.mem.canWrite (s.readReg64 (.gpr 1) + 24#64) 8 = true := by simpa using entry.outputWritable 3
  have grant4 : s.mem.canWrite (s.readReg64 (.gpr 1) + 32#64) 8 = true := by simpa using entry.outputWritable 4
  have grant5 : s.mem.canWrite (s.readReg64 (.gpr 1) + 40#64) 8 = true := by simpa using entry.outputWritable 5
  have readable := read_input base s entry
  have unfold_success : List.range 28 =
      [0, 1] ++ [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27] := by decide
  have unfold_high : List.range 12 ++ [28, 29] =
      [0, 1] ++ [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 28, 29] := by decide
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at untouched
  have ⟨u0, u2, u3, u4, u5, u6, u7, u9⟩ := untouched
  unfold finalState path
  split <;> (try split) <;> (try split) <;> (try split)
  all_goals
    first | rw [unfold_success] | rw [unfold_high] | skip
    first
    | rw [replay_append, readable]
    | rw [show replay base s (0 :: 1 :: _) = replay base (replay base s [0, 1]) _ by rfl, readable]
    simp_all [replay, instructions, ShellSize.Result.status, Reg.x0, Reg.x1, Reg.x2, Reg.x3, Reg.x4,
      Reg.x5, Reg.x6, Reg.x7, Reg.x9, Reg.lr, BitVec.add_assoc, if_lt_swap,
      Ne.symm u0, Ne.symm u2, Ne.symm u3, Ne.symm u4, Ne.symm u5, Ne.symm u6, Ne.symm u7,
      Ne.symm u9]

/-- Every byte outside the layout is preserved on every return. -/
theorem memory_frame (base : BitVec 64) (s : State) (entry : Entry base s) (address : BitVec 64)
    (outside : ∀ i : Fin 48, address ≠ s.readReg64 .x1 + BitVec.ofNat 64 i.val) :
    (finalState base s).mem.cells address = s.mem.cells address := by
  rw [(refinement base s entry).2.1]
  unfold referenceMemory
  cases reference (params s) with
  | invalidConfig => rfl
  | ok size =>
    dsimp only [writeLayout]
    rw [field_outside _ (a := (s.readReg64 .x1 + 40#64)) (by simp [Field,Reg.x1]) _ _ outside]
    rw [field_outside _ (a := (s.readReg64 .x1 + 32#64)) (by simp [Field,Reg.x1]) _ _ outside]
    rw [field_outside _ (a := (s.readReg64 .x1 + 24#64)) (by simp [Field,Reg.x1]) _ _ outside]
    rw [field_outside _ (a := (s.readReg64 .x1 + 16#64)) (by simp [Field,Reg.x1]) _ _ outside]
    rw [field_outside _ (a := (s.readReg64 .x1 + 8#64)) (by simp [Field,Reg.x1]) _ _ outside]
    rw [field_outside _ (a := (s.readReg64 .x1)) (by simp [Field,Reg.x1]) _ _ outside]


end Libp2p.ShellLayout.ARM64
