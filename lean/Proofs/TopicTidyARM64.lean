import Proofs.TopicTidyARM64Steps

namespace Libp2p.TopicTidy.ARM64

open Arm64
open Libp2p.VarintLength.ARM64 (StepsN write64_outside ambient)

def replay (base : BitVec 64) (s : State) : List Nat → State
  | [] => s
  | i :: rest => replay base ((program base).evalInst (instructions)[i]! s) rest

theorem replay_append (base : BitVec 64) (s : State) (a b : List Nat) :
    replay base s (a ++ b) = replay base (replay base s a) b := by
  induction a generalizing s with
  | nil => rfl
  | cons i rest ih => exact ih _

private theorem write64_loaded {base p : BitVec 64} {m : Memory} (v : BitVec 64)
    (loaded : HasImage base m)
    (disjoint : ∀ (i : Fin 11) (j : Fin 4) (k : Fin 8),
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
inductive Ready (base topic : BitVec 64) : State → List Nat → Prop
  | done (s : State) : Ready base topic s []
  | next {s : State} {i : Nat} {rest : List Nat}
      (bound : i < (words).length) (loaded : HasImage base s.mem)
      (running : s.status = .Running) (pc : s.pc = base + BitVec.ofNat 64 (4 * i))
      (grant : accessGranted s (instructions)[i]!)
      (event : observe s (instructions)[i]! = eventAt base topic i)
      (ready : Ready base topic ((program base).evalInst (instructions)[i]! s) rest) :
      Ready base topic s (i :: rest)

/-- A proved path yields a trace of actual pinned-model fetch/execute steps. -/
theorem Ready.retires {base topic : BitVec 64} {s : State} {indices : List Nat}
    (ready : Ready base topic s indices) :
    StepsN (program base) indices.length s (replay base s indices) := by
  induction ready with
  | done => exact .refl _
  | @next s i rest bound loaded running pc _ _ _ ih =>
    refine .step (.exec running ?_) ih
    rw [pc]
    have bound' : i < (instructions).length := bound
    simpa only [getElem!_pos (instructions) i bound'] using fetch_instruction loaded ⟨i, bound⟩


theorem Ready.observed {base topic : BitVec 64} {s : State} {indices : List Nat}
    (ready : Ready base topic s indices) :
    Retires (program base) (indices.map (eventAt base topic)) s (replay base s indices) := by
  induction ready with
  | done => exact .done _
  | @next s i rest bound loaded running pc grant event _ ih =>
    simp only [List.map_cons, replay]
    rw [← event]
    have bound' : i < (instructions).length := bound
    have leaf : (instructions)[i]! ∈ instructions := by
      rw [getElem!_pos (instructions) i bound']
      exact List.getElem_mem _
    have fetched : (program base).fetchMem s.mem s.pc = some (instructions)[i]! := by
      rw [pc]
      simpa only [getElem!_pos (instructions) i bound'] using fetch_instruction loaded ⟨i, bound⟩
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


private theorem preserve_code (base : BitVec 64) (s : State) (entry : Entry base s) :
    HasImage base (s.mem.write64 (s.readReg64 .x0) 0) := by
  apply write64_loaded _ entry.loaded
  intro i j k
  let pos : Fin 44 := ⟨4 * i.val + j.val, by omega⟩
  simpa [pos, BitVec.ofNat_add, BitVec.add_assoc] using Ne.symm (entry.codeSeparate k pos)

def finalState (base : BitVec 64) (s : State) : State := replay base s (path s)

set_option maxHeartbeats 8000000 in
set_option linter.unusedSimpArgs false in
theorem execution (base : BitVec 64) (s : State) (entry : Entry base s) :
    Ready base (s.readReg64 .x0) s (path s) ∧
    let f := finalState base s
    f.readReg64 .x0 = 0#64 ∧ f.mem = referenceMemory s ∧
      f.pc = s.readReg64 .lr ∧ f.status = .Running ∧ f.sp = s.sp ∧ ambient f = ambient s ∧
      (∀ i : BitVec 5, i ∉ [0#5, 1#5, 2#5] → f.readReg64 (.gpr i) = s.readReg64 (.gpr i)) := by
  let s1 := (s.writeReg64 .x1 (field s 8)).advancePC
  have permit0 : s.mem.canRead (s.readReg64 .x0 + 8) 8 = true := by
    simpa [read_write_gpr] using entry.fieldsReadable 8 (by decide)
  have step0 : (program base).evalInst instructions[0]! s = s1 := by
    change (program base).evalInst (.ldr .W64 .X64 false .x1 (.Offset .x0 8)) s = _
    rw [load_field _ _ _ _ permit0]
    all_goals simp [s1, field, read_write_gpr]
  let s2 := (s1.writeReg64 .x2 (field s 312)).advancePC
  have permit1 : s1.mem.canRead (s1.readReg64 .x0 + 312) 8 = true := by
    simpa [s1, read_write_gpr] using entry.fieldsReadable 312 (by decide)
  have step1 : (program base).evalInst instructions[1]! s1 = s2 := by
    change (program base).evalInst (.ldr .W64 .X64 false .x2 (.Offset .x0 312)) s1 = _
    rw [load_field _ _ _ _ permit1]
    all_goals simp [s2, field, s1, read_write_gpr]
  let s3 := (s2.writeReg64 .x1 ((field s 8 ||| field s 312))).advancePC
  have step2 : (program base).evalInst instructions[2]! s2 = s3 := by
    change (program base).evalInst (.logicalShift .W64 .ORR .x1 .x1 .x2 .LSL 0) s2 = _
    rw [combine_fields]
    simp [s1, s2, s3, read_write_gpr]
  let s4 := (s3.writeReg64 .x2 (field s 288)).advancePC
  have permit3 : s3.mem.canRead (s3.readReg64 .x0 + 288) 8 = true := by
    simpa [s1, s2, s3, read_write_gpr] using entry.fieldsReadable 288 (by decide)
  have step3 : (program base).evalInst instructions[3]! s3 = s4 := by
    change (program base).evalInst (.ldr .W64 .X64 false .x2 (.Offset .x0 288)) s3 = _
    rw [load_field _ _ _ _ permit3]
    all_goals simp [s4, field, s1, s2, s3, read_write_gpr]
  let s5 := (s4.writeReg64 .x1 (((field s 8 ||| field s 312) ||| field s 288))).advancePC
  have step4 : (program base).evalInst instructions[4]! s4 = s5 := by
    change (program base).evalInst (.logicalShift .W64 .ORR .x1 .x1 .x2 .LSL 0) s4 = _
    rw [combine_fields]
    simp [s1, s2, s3, s4, s5, read_write_gpr]
  let s6 := (s5.writeReg64 .x2 (field s 296)).advancePC
  have permit5 : s5.mem.canRead (s5.readReg64 .x0 + 296) 8 = true := by
    simpa [s1, s2, s3, s4, s5, read_write_gpr] using entry.fieldsReadable 296 (by decide)
  have step5 : (program base).evalInst instructions[5]! s5 = s6 := by
    change (program base).evalInst (.ldr .W64 .X64 false .x2 (.Offset .x0 296)) s5 = _
    rw [load_field _ _ _ _ permit5]
    all_goals simp [s6, field, s1, s2, s3, s4, s5, read_write_gpr]
  let s7 := (s6.writeReg64 .x1 ((((field s 8 ||| field s 312) ||| field s 288) ||| field s 296))).advancePC
  have step6 : (program base).evalInst instructions[6]! s6 = s7 := by
    change (program base).evalInst (.logicalShift .W64 .ORR .x1 .x1 .x2 .LSL 0) s6 = _
    rw [combine_fields]
    simp [s1, s2, s3, s4, s5, s6, s7, read_write_gpr]

  have total : s7.readReg64 .x1 = field s7 8 ||| field s7 312 ||| field s7 288 ||| field s7 296 := by
    simp [field, s7, s6, s5, s4, s3, s2, s1, read_write_gpr]
  have release_eq : release s7 ↔ release s := by
    simp [release, field, s7, s6, s5, s4, s3, s2, s1, read_write_gpr]
  have writable : s7.mem.canWrite (s7.readReg64 .x0) 8 = true := by
    simpa [s7, s6, s5, s4, s3, s2, s1, read_write_gpr] using entry.usedWritable
  by_cases canRelease : release s
  · have decision : release s7 := release_eq.mpr canRelease
    let s8 := s7.advancePC
    have step7 : (program base).evalInst instructions[7]! s7 = s8 := by
      rw [conditional_release _ _ total, if_pos decision]
    let s9 := (s8.setMem (s.mem.write64 (s.readReg64 .x0) 0)).advancePC
    have step8 : (program base).evalInst instructions[8]! s8 = s9 := by
      rw [clear_used _ _ (by simpa [s8] using writable)]
      simp [s9, s8, s7, s6, s5, s4, s3, s2, s1, read_write_gpr]
    let result := (s9.writeReg64 .x0 0).advancePC
    have path_eq : path s = [0,1,2,3,4,5,6,7,8,9,10] :=
      if_pos canRelease
    have memory_eq : referenceMemory s = s.mem.write64 (s.readReg64 .x0) 0 :=
      if_pos canRelease
    have imageAfter : HasImage base (s.mem.write64 (s.readReg64 .x0) 0) :=
      preserve_code base s entry
    have step9 : (program base).evalInst instructions[9]! s9 = result := return_status _ _
    have step10 : (program base).evalInst instructions[10]! result = result.setPC (s.readReg64 .lr) := by
      rw [return_to_caller]
      simp [result, s9, s8, s7, s6, s5, s4, s3, s2, s1, read_write_gpr, Reg.lr]
    rw [path_eq]
    constructor
    · refine Ready.next (i := 0) (by decide) entry.loaded entry.running
        (by simp [s1, s2, s3, s4, s5, s6, s7, s8, s9, result, entry.pc, BitVec.add_assoc])
        permit0
        (by simp [observe, instructions, eventAt, evalAddrMode, s1, s2, s3, s4, s5, s6, s7, s8, s9, result, entry.pc, BitVec.add_assoc, read_write_gpr]) ?_
      rw [step0]
      refine Ready.next (i := 1) (by decide) entry.loaded entry.running
        (by simp [s1, s2, s3, s4, s5, s6, s7, s8, s9, result, entry.pc, BitVec.add_assoc])
        permit1
        (by simp [observe, instructions, eventAt, evalAddrMode, s1, s2, s3, s4, s5, s6, s7, s8, s9, result, entry.pc, BitVec.add_assoc, read_write_gpr]) ?_
      rw [step1]
      refine Ready.next (i := 2) (by decide) entry.loaded entry.running
        (by simp [s1, s2, s3, s4, s5, s6, s7, s8, s9, result, entry.pc, BitVec.add_assoc])
        True.intro
        (by simp [observe, instructions, eventAt, evalAddrMode, s1, s2, s3, s4, s5, s6, s7, s8, s9, result, entry.pc, BitVec.add_assoc, read_write_gpr]) ?_
      rw [step2]
      refine Ready.next (i := 3) (by decide) entry.loaded entry.running
        (by simp [s1, s2, s3, s4, s5, s6, s7, s8, s9, result, entry.pc, BitVec.add_assoc])
        permit3
        (by simp [observe, instructions, eventAt, evalAddrMode, s1, s2, s3, s4, s5, s6, s7, s8, s9, result, entry.pc, BitVec.add_assoc, read_write_gpr]) ?_
      rw [step3]
      refine Ready.next (i := 4) (by decide) entry.loaded entry.running
        (by simp [s1, s2, s3, s4, s5, s6, s7, s8, s9, result, entry.pc, BitVec.add_assoc])
        True.intro
        (by simp [observe, instructions, eventAt, evalAddrMode, s1, s2, s3, s4, s5, s6, s7, s8, s9, result, entry.pc, BitVec.add_assoc, read_write_gpr]) ?_
      rw [step4]
      refine Ready.next (i := 5) (by decide) entry.loaded entry.running
        (by simp [s1, s2, s3, s4, s5, s6, s7, s8, s9, result, entry.pc, BitVec.add_assoc])
        permit5
        (by simp [observe, instructions, eventAt, evalAddrMode, s1, s2, s3, s4, s5, s6, s7, s8, s9, result, entry.pc, BitVec.add_assoc, read_write_gpr]) ?_
      rw [step5]
      refine Ready.next (i := 6) (by decide) entry.loaded entry.running
        (by simp [s1, s2, s3, s4, s5, s6, s7, s8, s9, result, entry.pc, BitVec.add_assoc])
        True.intro
        (by simp [observe, instructions, eventAt, evalAddrMode, s1, s2, s3, s4, s5, s6, s7, s8, s9, result, entry.pc, BitVec.add_assoc, read_write_gpr]) ?_
      rw [step6]
      refine Ready.next (i := 7) (by decide) entry.loaded entry.running
        (by simp [s1, s2, s3, s4, s5, s6, s7, s8, s9, result, entry.pc, BitVec.add_assoc])
        True.intro
        (by simp [observe, instructions, eventAt, evalAddrMode, s1, s2, s3, s4, s5, s6, s7, s8, s9, result, entry.pc, BitVec.add_assoc, read_write_gpr]) ?_
      rw [step7]
      refine Ready.next (i := 8) (by decide) entry.loaded entry.running
        (by simp [s1, s2, s3, s4, s5, s6, s7, s8, s9, result, entry.pc, BitVec.add_assoc])
        (by simpa [s8, accessGranted, instructions, evalAddrMode] using writable)
        (by simp [observe, instructions, eventAt, evalAddrMode, s1, s2, s3, s4, s5, s6, s7, s8, s9, result, entry.pc, BitVec.add_assoc, read_write_gpr]) ?_
      rw [step8]
      refine Ready.next (i := 9) (by decide) imageAfter entry.running
        (by simp [s1, s2, s3, s4, s5, s6, s7, s8, s9, result, entry.pc, BitVec.add_assoc])
        True.intro
        (by simp [observe, instructions, eventAt, evalAddrMode, s1, s2, s3, s4, s5, s6, s7, s8, s9, result, entry.pc, BitVec.add_assoc, read_write_gpr]) ?_
      rw [step9]
      refine Ready.next (i := 10) (by decide) imageAfter entry.running
        (by simp [s1, s2, s3, s4, s5, s6, s7, s8, s9, result, entry.pc, BitVec.add_assoc])
        True.intro
        (by simp [observe, instructions, eventAt, evalAddrMode, s1, s2, s3, s4, s5, s6, s7, s8, s9, result, entry.pc, BitVec.add_assoc, read_write_gpr]) ?_
      rw [step10]
      exact .done _
    · unfold finalState
      rw [path_eq]
      simp only [replay, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9, step10]
      rw [memory_eq]
      have regKeep (i : BitVec 5) (h : i ∉ [0#5,1#5,2#5]) :
          (result.setPC (s.readReg64 .lr)).readReg64 (.gpr i) = s.readReg64 (.gpr i) := by
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h
        simp [result, s1, s2, s3, s4, s5, s6, s7, s8, s9, read_write_gpr, Ne.symm h.1, Ne.symm h.2.1, Ne.symm h.2.2]
      exact ⟨by simp [result, read_write_gpr], rfl, rfl, entry.running, rfl, rfl, regKeep⟩
  · have decision : ¬ release s7 := mt release_eq.mp canRelease
    let s8 := s7.setPC (s7.pc + 8)
    have step7 : (program base).evalInst instructions[7]! s7 = s8 := by
      rw [conditional_release _ _ total, if_neg decision]
    let result := (s8.writeReg64 .x0 0).advancePC
    have path_eq : path s = [0,1,2,3,4,5,6,7,9,10] :=
      if_neg canRelease
    have memory_eq : referenceMemory s = s.mem :=
      if_neg canRelease
    have imageAfter : HasImage base s.mem :=
      entry.loaded
    have step9 : (program base).evalInst instructions[9]! s8 = result := return_status _ _
    have step10 : (program base).evalInst instructions[10]! result = result.setPC (s.readReg64 .lr) := by
      rw [return_to_caller]
      simp [result, s8, s7, s6, s5, s4, s3, s2, s1, read_write_gpr, Reg.lr]
    rw [path_eq]
    constructor
    · refine Ready.next (i := 0) (by decide) entry.loaded entry.running
        (by simp [s1, s2, s3, s4, s5, s6, s7, s8, result, entry.pc, BitVec.add_assoc])
        permit0
        (by simp [observe, instructions, eventAt, evalAddrMode, s1, s2, s3, s4, s5, s6, s7, s8, result, entry.pc, BitVec.add_assoc, read_write_gpr]) ?_
      rw [step0]
      refine Ready.next (i := 1) (by decide) entry.loaded entry.running
        (by simp [s1, s2, s3, s4, s5, s6, s7, s8, result, entry.pc, BitVec.add_assoc])
        permit1
        (by simp [observe, instructions, eventAt, evalAddrMode, s1, s2, s3, s4, s5, s6, s7, s8, result, entry.pc, BitVec.add_assoc, read_write_gpr]) ?_
      rw [step1]
      refine Ready.next (i := 2) (by decide) entry.loaded entry.running
        (by simp [s1, s2, s3, s4, s5, s6, s7, s8, result, entry.pc, BitVec.add_assoc])
        True.intro
        (by simp [observe, instructions, eventAt, evalAddrMode, s1, s2, s3, s4, s5, s6, s7, s8, result, entry.pc, BitVec.add_assoc, read_write_gpr]) ?_
      rw [step2]
      refine Ready.next (i := 3) (by decide) entry.loaded entry.running
        (by simp [s1, s2, s3, s4, s5, s6, s7, s8, result, entry.pc, BitVec.add_assoc])
        permit3
        (by simp [observe, instructions, eventAt, evalAddrMode, s1, s2, s3, s4, s5, s6, s7, s8, result, entry.pc, BitVec.add_assoc, read_write_gpr]) ?_
      rw [step3]
      refine Ready.next (i := 4) (by decide) entry.loaded entry.running
        (by simp [s1, s2, s3, s4, s5, s6, s7, s8, result, entry.pc, BitVec.add_assoc])
        True.intro
        (by simp [observe, instructions, eventAt, evalAddrMode, s1, s2, s3, s4, s5, s6, s7, s8, result, entry.pc, BitVec.add_assoc, read_write_gpr]) ?_
      rw [step4]
      refine Ready.next (i := 5) (by decide) entry.loaded entry.running
        (by simp [s1, s2, s3, s4, s5, s6, s7, s8, result, entry.pc, BitVec.add_assoc])
        permit5
        (by simp [observe, instructions, eventAt, evalAddrMode, s1, s2, s3, s4, s5, s6, s7, s8, result, entry.pc, BitVec.add_assoc, read_write_gpr]) ?_
      rw [step5]
      refine Ready.next (i := 6) (by decide) entry.loaded entry.running
        (by simp [s1, s2, s3, s4, s5, s6, s7, s8, result, entry.pc, BitVec.add_assoc])
        True.intro
        (by simp [observe, instructions, eventAt, evalAddrMode, s1, s2, s3, s4, s5, s6, s7, s8, result, entry.pc, BitVec.add_assoc, read_write_gpr]) ?_
      rw [step6]
      refine Ready.next (i := 7) (by decide) entry.loaded entry.running
        (by simp [s1, s2, s3, s4, s5, s6, s7, s8, result, entry.pc, BitVec.add_assoc])
        True.intro
        (by simp [observe, instructions, eventAt, evalAddrMode, s1, s2, s3, s4, s5, s6, s7, s8, result, entry.pc, BitVec.add_assoc, read_write_gpr]) ?_
      rw [step7]
      refine Ready.next (i := 9) (by decide) imageAfter entry.running
        (by simp [s1, s2, s3, s4, s5, s6, s7, s8, result, entry.pc, BitVec.add_assoc])
        True.intro
        (by simp [observe, instructions, eventAt, evalAddrMode, s1, s2, s3, s4, s5, s6, s7, s8, result, entry.pc, BitVec.add_assoc, read_write_gpr]) ?_
      rw [step9]
      refine Ready.next (i := 10) (by decide) imageAfter entry.running
        (by simp [s1, s2, s3, s4, s5, s6, s7, s8, result, entry.pc, BitVec.add_assoc])
        True.intro
        (by simp [observe, instructions, eventAt, evalAddrMode, s1, s2, s3, s4, s5, s6, s7, s8, result, entry.pc, BitVec.add_assoc, read_write_gpr]) ?_
      rw [step10]
      exact .done _
    · unfold finalState
      rw [path_eq]
      simp only [replay, step0, step1, step2, step3, step4, step5, step6, step7, step9, step10]
      rw [memory_eq]
      have regKeep (i : BitVec 5) (h : i ∉ [0#5,1#5,2#5]) :
          (result.setPC (s.readReg64 .lr)).readReg64 (.gpr i) = s.readReg64 (.gpr i) := by
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h
        simp [result, s1, s2, s3, s4, s5, s6, s7, s8, read_write_gpr, Ne.symm h.1, Ne.symm h.2.1, Ne.symm h.2.2]
      exact ⟨by simp [result, read_write_gpr], rfl, rfl, entry.running, rfl, rfl, regKeep⟩

theorem actual_steps (base : BitVec 64) (s : State) (entry : Entry base s) :
    StepsN (program base) (path s).length s (finalState base s) :=
  (execution base s entry).1.retires

theorem observed_steps (base : BitVec 64) (s : State) (entry : Entry base s) :
    Retires (program base) (callTrace base s) s (finalState base s) :=
  (execution base s entry).1.observed

theorem refinement (base : BitVec 64) (s : State) (entry : Entry base s) :
    let f := finalState base s
    f.readReg64 .x0 = 0#64 ∧ f.mem = referenceMemory s ∧
      f.pc = s.readReg64 .lr ∧ f.status = .Running ∧ f.sp = s.sp ∧ ambient f = ambient s ∧
      (∀ i : BitVec 5, i ∉ [0#5, 1#5, 2#5] → f.readReg64 (.gpr i) = s.readReg64 (.gpr i)) :=
  (execution base s entry).2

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

end Libp2p.TopicTidy.ARM64
