import Requirements.SeenArgsKeepARM64
import Proofs.ShellSizeARM64Steps
import Proofs.SeenArgsKeepReference
import Proofs.VarintLengthARM64Concurrency

namespace Libp2p.SeenArgsKeep.ARM64

open Arm64
open Libp2p.VarintLength.ARM64 (StepsN write64_outside ambient write8_allPerm)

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
    (disjoint : ∀ (i : Fin 7) (j : Fin 4) (k : Fin 8),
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
      (bound : i < (words).length) (loaded : HasImage base s.mem)
      (running : s.status = .Running) (pc : s.pc = base + BitVec.ofNat 64 (4 * i))
      (grant : accessGranted s (instructions)[i]!)
      (event : observe s (instructions)[i]! = eventAt base input output i)
      (ready : Ready base input output ((program base).evalInst (instructions)[i]! s) rest) :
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
    have bound' : i < (instructions).length := bound
    simpa only [getElem!_pos (instructions) i bound'] using fetch_instruction loaded ⟨i, bound⟩


theorem Ready.observed {base input output : BitVec 64} {s : State} {indices : List Nat}
    (ready : Ready base input output s indices) :
    Retires (program base) (indices.map (eventAt base input output)) s (replay base s indices) := by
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

private theorem preserve_code (base : BitVec 64) (s : State) (entry : Entry base s)
    (mem : Memory) (loaded : HasImage base mem) (off : Fin 2) (v : BitVec 64) :
    HasImage base (mem.write64 (s.readReg64 .x1 + BitVec.ofNat 64 (8 * off.val)) v) := by
  apply write64_loaded _ loaded
  intro i j k
  let pos : Fin 28 := ⟨4 * i.val + j.val, by omega⟩
  let cell : Fin 16 := ⟨8 * off.val + k.val, by have := off.isLt; omega⟩
  have apart := Ne.symm (entry.codeSeparate cell pos)
  simpa [pos, cell, BitVec.ofNat_add, BitVec.add_assoc] using apart

theorem store (base : BitVec 64) (s : State) (rd : Reg) (off : BitVec 64)
    (grant : s.mem.canWrite (s.readReg64 .x1 + off) 8 = true) :
    (program base).evalInst (.str .X64 rd (.Offset .x1 off)) s =
      (s.setMem (s.mem.write64 (s.readReg64 .x1 + off) (s.readReg64 rd))).advancePC := by
  change (if !s.mem.canWrite (s.readReg64 .x1 + off) 8 then _ else _) = _
  simp [grant, Memory.writeSized]

private theorem doubleCapacity (base : BitVec 64) (s : State) :
    (program base).evalInst (.addSubShift .W64 .ADD x10 x10 x10 .LSL 0) s =
      (s.writeReg64 x10 (s.readReg64 x10 + s.readReg64 x10)).advancePC := by
  let v := s.readReg64 x10
  change (s.writeReg64 x10 (evalAddSub .W64 .ADD v (v <<< 0) none).1).advancePC = _
  rw [BitVec.shiftLeft_zero]
  have exactSum : (evalAddSub .W64 .ADD v v none).1 = v + v := by
    change (0#65 + (v.setWidth 65 + v.setWidth 65)).setWidth 64 = _
    rw [BitVec.zero_add, BitVec.setWidth_add _ _ (by decide)]
    simp [BitVec.setWidth_setWidth_of_le _ (by decide : 64 ≤ 65)]
  rw [exactSum]

def finalState (base : BitVec 64) (s : State) : State := replay base s path

set_option linter.unusedSimpArgs false in
set_option linter.unnecessarySimpa false in
theorem execution (base : BitVec 64) (s : State) (entry : Entry base s) :
    Ready base (s.readReg64 .x0) (s.readReg64 .x1) s path ∧
    let f := finalState base s
    f.readReg64 .x0 = 0#64 ∧ f.mem = referenceMemory s ∧
      f.pc = s.readReg64 .lr ∧ f.status = .Running ∧ f.sp = s.sp ∧ ambient f = ambient s ∧
      (∀ i : BitVec 5, i ∉ [0#5, 9#5, 10#5] → f.readReg64 (.gpr i) = s.readReg64 (.gpr i)) := by
  let h := header s
  let a := (s.writeReg64 x9 h.indexOffset).advancePC
  let b := (a.writeReg64 x10 h.capacity).advancePC
  let c := (b.writeReg64 x10 (reference h).slots).advancePC
  let d := (c.setMem (offsetMemory s)).advancePC
  let e := (d.setMem (referenceMemory s)).advancePC
  let f := (e.writeReg64 .x0 0).advancePC
  have live := entry.running
  have pc := entry.pc
  have loadCapacity : a.mem.canRead (a.readReg64 .x0 + 0) 8 = true := by
    change s.mem.canRead (s.readReg64 .x0 + 0#64) 8 = true
    simpa only [BitVec.add_zero] using entry.sizeReadable
  have h0 : (program base).evalInst instructions[0]! s = a :=
    Libp2p.ShellSize.ARM64.load base s x9 8 entry.offsetReadable
  have h1 : (program base).evalInst instructions[1]! a = b := by
    change (Libp2p.ShellSize.ARM64.program base).evalInst (.ldr .W64 .X64 false x10 (.Offset .x0 0)) a = _
    rw [Libp2p.ShellSize.ARM64.load base a x10 0 loadCapacity]
    simp [a, b, h, header]
  have h2 : (program base).evalInst instructions[2]! b = c := by
    change (program base).evalInst (.addSubShift .W64 .ADD x10 x10 x10 .LSL 0) b = _
    rw [doubleCapacity]
    unfold c
    rw [reference_slots]
    rfl
  have grant : c.mem.canWrite (c.readReg64 .x1 + 0) 8 = true := by
    change s.mem.canWrite (s.readReg64 .x1 + 0#64) 8 = true
    simpa only [BitVec.add_zero] using entry.outputWritable
  have grantHigh : d.mem.canWrite (d.readReg64 .x1 + 8) 8 = true := by
    change (offsetMemory s).canWrite (s.readReg64 .x1 + 8) 8 = true
    simpa only [offsetMemory, Memory.write64, Memory.canWrite, write8_allPerm] using entry.slotsWritable
  have h3 : (program base).evalInst instructions[3]! c = d := by
    change (program base).evalInst (.str .X64 x9 (.Offset .x1 0)) c = _
    rw [store base c x9 0 grant, show c.readReg64 .x1 + (0 : BitVec 64) = c.readReg64 .x1 from BitVec.add_zero _]
    rfl
  have h4 : (program base).evalInst instructions[4]! d = e := store base d x10 8 grantHigh
  have h5 : (program base).evalInst instructions[5]! e = f := rfl
  have aPC : a.pc = base + 4 := by
    change s.pc + 4 = _
    rw [pc]
  have bPC : b.pc = base + 8 := by
    change a.pc + 4 = _
    rw [aPC, BitVec.add_assoc]
    rfl
  have cPC : c.pc = base + 12 := by
    change b.pc + 4 = _
    rw [bPC, BitVec.add_assoc]
    rfl
  have dPC : d.pc = base + 16 := by
    change c.pc + 4 = _
    rw [cPC, BitVec.add_assoc]
    rfl
  have ePC : e.pc = base + 20 := by
    change d.pc + 4 = _
    rw [dPC, BitVec.add_assoc]
    rfl
  have fPC : f.pc = base + 24 := by
    change e.pc + 4 = _
    rw [ePC, BitVec.add_assoc]
    rfl
  have low : HasImage base (offsetMemory s) := by
    simpa using preserve_code base s entry s.mem entry.loaded 0 (reference h).indexOffset
  have high : HasImage base (referenceMemory s) :=
    preserve_code base s entry (offsetMemory s) low 1 (reference h).slots
  constructor
  · unfold path
    refine .next (by decide) entry.loaded live (by simpa using pc) entry.offsetReadable ?_ ?_
    · change (s.pc, some (s.readReg64 .x0 + 8#64, 8)) = _
      rw [pc]
      simp [eventAt]
    rw [h0]
    refine .next (by decide) entry.loaded live (by simpa using aPC) loadCapacity ?_ ?_
    · change (a.pc, some (a.readReg64 .x0 + 0#64, 8)) = _
      rw [aPC, BitVec.add_zero]
      rfl
    rw [h1]
    refine .next (by decide) entry.loaded live (by simpa using bPC) trivial ?_ ?_
    · change (b.pc, none) = _
      rw [bPC]
      rfl
    rw [h2]
    refine .next (by decide) entry.loaded live (by simpa using cPC) grant ?_ ?_
    · change (c.pc, some (c.readReg64 .x1 + 0#64, 8)) = _
      rw [cPC, BitVec.add_zero]
      rfl
    rw [h3]
    refine .next (by decide) low live (by simpa using dPC) grantHigh ?_ ?_
    · change (d.pc, some (d.readReg64 .x1 + 8#64, 8)) = _
      rw [dPC]
      rfl
    rw [h4]
    refine .next (by decide) high live (by simpa using ePC) trivial ?_ ?_
    · change (e.pc, none) = _
      rw [ePC]
      rfl
    rw [h5]
    refine .next (by decide) high live (by simpa using fPC) trivial ?_ (.done _)
    · change (f.pc, none) = _
      rw [fPC]
      rfl
  · dsimp only [finalState, path, replay]
    rw [h0, h1, h2, h3, h4, h5]
    rw [show (program base).evalInst instructions[6]! f = f.setPC (f.readReg64 .lr) from rfl]
    refine ⟨rfl, rfl, rfl, live, rfl, rfl, ?_⟩
    intro i keep
    have k0 : i ≠ 0#5 := by simp_all
    have k9 : i ≠ 9#5 := by simp_all
    have k10 : i ≠ 10#5 := by simp_all
    simp [f, e, d, c, b, a, x9, x10, Reg.x0, Ne.symm k0, Ne.symm k9, Ne.symm k10]

theorem actual_steps (base : BitVec 64) (s : State) (entry : Entry base s) :
    StepsN (program base) path.length s (finalState base s) :=
  (execution base s entry).1.retires

theorem observed_steps (base : BitVec 64) (s : State) (entry : Entry base s) :
    Retires (program base) (callTrace base s) s (finalState base s) :=
  (execution base s entry).1.observed

theorem refinement (base : BitVec 64) (s : State) (entry : Entry base s) :
    let f := finalState base s
    f.readReg64 .x0 = 0#64 ∧ f.mem = referenceMemory s ∧
      f.pc = s.readReg64 .lr ∧ f.status = .Running ∧ f.sp = s.sp ∧ ambient f = ambient s ∧
      (∀ i : BitVec 5, i ∉ [0#5, 9#5, 10#5] → f.readReg64 (.gpr i) = s.readReg64 (.gpr i)) :=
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

end Libp2p.SeenArgsKeep.ARM64
