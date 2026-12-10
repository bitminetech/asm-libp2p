import Requirements.ShellPollEventsARM64
import Proofs.VarintLengthARM64
import Proofs.ShellPollEventsReference

namespace Libp2p.ShellPollEvents.ARM64

open Arm64
open Libp2p.VarintLength.ARM64 (StepsN write64_outside ambient)

def replay (layout : Layout) (base : BitVec 64) (s : State) : List Nat → State
  | [] => s
  | i :: rest => replay layout base ((program layout base).evalInst (instructions layout)[i]! s) rest

theorem replay_append (layout : Layout) (base : BitVec 64) (s : State) (a b : List Nat) :
    replay layout base s (a ++ b) = replay layout base (replay layout base s a) b := by
  induction a generalizing s with
  | nil => rfl
  | cons i rest ih => exact ih _

private theorem write64_loaded {layout : Layout} {base p : BitVec 64} {m : Memory} (v : BitVec 64)
    (loaded : HasImage layout base m)
    (disjoint : ∀ (i : Fin 6) (j : Fin 4) (k : Fin 8),
      base + BitVec.ofNat 64 (4 * i.val) + BitVec.ofNat 64 j.val ≠ p + BitVec.ofNat 64 k.val) :
    HasImage layout base (m.write64 p v) := by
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
inductive Ready (layout : Layout) (base input field output : BitVec 64) : State → List Nat → Prop
  | done (s : State) : Ready layout base input field output s []
  | next {s : State} {i : Nat} {rest : List Nat}
      (bound : i < (words layout).length) (loaded : HasImage layout base s.mem)
      (running : s.status = .Running) (pc : s.pc = base + BitVec.ofNat 64 (4 * i))
      (grant : accessGranted s (instructions layout)[i]!)
      (event : observe s (instructions layout)[i]! = eventAt base input field output i)
      (ready : Ready layout base input field output ((program layout base).evalInst (instructions layout)[i]! s) rest) :
      Ready layout base input field output s (i :: rest)

/-- A proved path yields a trace of actual pinned-model fetch/execute steps. -/
theorem Ready.retires {layout : Layout} {base input field output : BitVec 64} {s : State} {indices : List Nat}
    (ready : Ready layout base input field output s indices) :
    StepsN (program layout base) indices.length s (replay layout base s indices) := by
  induction ready with
  | done => exact .refl _
  | @next s i rest bound loaded running pc _ _ _ ih =>
    refine .step (.exec running ?_) ih
    rw [pc]
    have bound' : i < (instructions layout).length := bound
    simpa only [getElem!_pos (instructions layout) i bound'] using fetch_instruction loaded ⟨i, bound⟩


theorem Ready.observed {layout : Layout} {base input field output : BitVec 64} {s : State} {indices : List Nat}
    (ready : Ready layout base input field output s indices) :
    Retires layout (program layout base) (indices.map (eventAt base input field output)) s (replay layout base s indices) := by
  induction ready with
  | done => exact .done _
  | @next s i rest bound loaded running pc grant event _ ih =>
    simp only [List.map_cons, replay]
    rw [← event]
    have bound' : i < (instructions layout).length := bound
    have leaf : (instructions layout)[i]! ∈ instructions layout := by
      rw [getElem!_pos (instructions layout) i bound']
      exact List.getElem_mem _
    have fetched : (program layout base).fetchMem s.mem s.pc = some (instructions layout)[i]! := by
      rw [pc]
      simpa only [getElem!_pos (instructions layout) i bound'] using fetch_instruction loaded ⟨i, bound⟩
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

private theorem preserve_code (layout : Layout) (base : BitVec 64) (s : State) (entry : Entry layout base s) (v : BitVec 64) :
    HasImage layout base (s.mem.write64 (s.readReg64 .x2) v) := by
  apply write64_loaded _ entry.loaded
  intro i j k
  let pos : Fin 24 := ⟨4 * i.val + j.val, by omega⟩
  have apart := Ne.symm (entry.codeSeparate k pos)
  simpa [pos, BitVec.ofNat_add, BitVec.add_assoc] using apart

@[simp] theorem load_index (layout : Layout) (base : BitVec 64) (s : State)
    (grant : s.mem.canRead (s.readReg64 .x0) 8 = true) :
    (program layout base).evalInst (.ldr .W64 .X64 false .x0 (.Offset .x0 0)) s =
      (s.writeReg64 .x0 (indexWord s)).advancePC := by
  change (if !s.mem.canRead (s.readReg64 .x0 + 0) 8 then _ else _) = _
  simp [grant, Memory.readSized, State.writeReg, indexWord]

@[simp] theorem advance_address (layout : Layout) (base : BitVec 64) (s : State) :
    (program layout base).evalInst (.addSubShift .W64 .ADD .x1 .x1 .x0 .LSL layout.shift) s =
      (s.writeReg64 .x1 ((s.readReg64 .x1) + ((s.readReg64 .x0) <<< layout.shift))).advancePC := by
  simp [Program.evalInst, execInstWithSvc, evalAddSub, shiftVal, AddWithCarry64, State.writeReg, State.readReg, shift64, BitVec.setWidth_add _ _ (by decide : 64 ≤ 65), BitVec.add_comm]
  rw [Nat.mod_eq_of_lt (show layout.shift < 64 by cases layout <;> decide)]

@[simp] theorem load_field (layout : Layout) (base : BitVec 64) (s : State)
    (grant : s.mem.canRead (s.readReg64 .x1 + BitVec.ofNat 64 layout.reventsOffset) 2 = true) :
    (program layout base).evalInst (.ldr .W32 .H16 false .x0
        (.Offset .x1 (BitVec.ofNat 64 layout.reventsOffset))) s =
      (s.writeReg64 .x0 (output (s.mem.read16 (s.readReg64 .x1 +
        BitVec.ofNat 64 layout.reventsOffset)))).advancePC := by
  change (if !s.mem.canRead (s.readReg64 .x1 + BitVec.ofNat 64 layout.reventsOffset) 2 then _ else _) = _
  simp [grant, Memory.readSized, State.writeReg, output, BitVec.setWidth_setWidth]

@[simp] theorem store_output (layout : Layout) (base : BitVec 64) (s : State)
    (grant : s.mem.canWrite (s.readReg64 .x2) 8 = true) :
    (program layout base).evalInst (.str .X64 .x0 (.Offset .x2 0)) s =
      (s.setMem (s.mem.write64 (s.readReg64 .x2) (s.readReg64 .x0))).advancePC := by
  change (if !s.mem.canWrite (s.readReg64 .x2 + 0) 8 then _ else _) = _
  simp [grant, Memory.writeSized]

@[simp] theorem zero_status (layout : Layout) (base : BitVec 64) (s : State) :
    (program layout base).evalInst (.moveWide .W64 .MOVZ .x0 0 0) s =
      (s.writeReg64 .x0 0).advancePC := rfl

@[simp] theorem return_pc (layout : Layout) (base : BitVec 64) (s : State) :
    (program layout base).evalInst (.ret .lr) s = s.setPC (s.readReg64 .lr) := rfl
set_option linter.unusedSimpArgs false in
theorem execution (layout : Layout) (base : BitVec 64) (s : State) (entry : Entry layout base s) :
    Ready layout base (s.readReg64 .x0) (readAddress layout s) (s.readReg64 .x2) s path ∧
    let f := replay layout base s path
    f.readReg64 .x0 = 0#64 ∧ f.mem = referenceMemory layout s ∧
      f.pc = s.readReg64 .lr ∧ f.status = .Running ∧ f.sp = s.sp := by
  let a := (s.writeReg64 .x0 (indexWord s)).advancePC
  let b := (a.writeReg64 .x1 ((s.readReg64 .x1) + ((indexWord s) <<< layout.shift))).advancePC
  let c := (b.writeReg64 .x0 (referenceOutput layout s)).advancePC
  let d := (c.setMem (referenceMemory layout s)).advancePC
  let e := (d.writeReg64 .x0 0).advancePC
  have h0 : (program layout base).evalInst (instructions layout)[0]! s = a :=
    load_index layout base s entry.indexReadable
  have h1 : (program layout base).evalInst (instructions layout)[1]! a = b := by
    rw [show (instructions layout)[1]! = .addSubShift .W64 .ADD .x1 .x1 .x0 .LSL layout.shift from rfl,
      advance_address]
    simp only [a, b, read_advance, Reg.x0, Reg.x1, read_write_gpr]
    rfl
  have fieldAddr : b.readReg64 .x1 + BitVec.ofNat 64 layout.reventsOffset = readAddress layout s := by
    simp only [b, read_advance, Reg.x1, read_write_gpr]
    rfl
  have hField : b.mem.canRead (b.readReg64 .x1 + BitVec.ofNat 64 layout.reventsOffset) 2 = true := by
    rw [fieldAddr]
    exact entry.fieldReadable
  have h2 : (program layout base).evalInst (instructions layout)[2]! b = c := by
    rw [show (instructions layout)[2]! = .ldr .W32 .H16 false .x0
      (.Offset .x1 (BitVec.ofNat 64 layout.reventsOffset)) from rfl, load_field layout base b hField, fieldAddr]
    rfl
  have outAddr : c.readReg64 .x2 = s.readReg64 .x2 := by
    simp only [a, b, c, read_advance, Reg.x0, Reg.x1, Reg.x2, read_write_gpr]
    rfl
  have outVal : c.readReg64 .x0 = referenceOutput layout s := by
    simp only [c, Reg.x0, read_advance, read_write_gpr]
    rfl
  have hOut : c.mem.canWrite (c.readReg64 .x2) 8 = true := by
    rw [outAddr]
    exact entry.outputWritable
  have h3 : (program layout base).evalInst (instructions layout)[3]! c = d := by
    rw [show (instructions layout)[3]! = .str .X64 .x0 (.Offset .x2 0) from rfl,
      store_output layout base c hOut, outAddr, outVal]
    rfl
  have h4 : (program layout base).evalInst (instructions layout)[4]! d = e :=
    zero_status layout base d
  have live := entry.running
  have pc := entry.pc
  have aPC : a.pc = base + 4 := by change s.pc + 4 = _; rw [pc]
  have bPC : b.pc = base + 8 := by change a.pc + 4 = _; rw [aPC, BitVec.add_assoc]; rfl
  have cPC : c.pc = base + 12 := by change b.pc + 4 = _; rw [bPC, BitVec.add_assoc]; rfl
  have dPC : d.pc = base + 16 := by change c.pc + 4 = _; rw [cPC, BitVec.add_assoc]; rfl
  have ePC : e.pc = base + 20 := by change d.pc + 4 = _; rw [dPC, BitVec.add_assoc]; rfl
  have loaded := entry.loaded
  have written := preserve_code layout base s entry (referenceOutput layout s)
  constructor
  · unfold path
    refine .next (by change _ < 6; decide) loaded live (by simpa using pc) ?_ ?_ ?_
    · change s.mem.canRead (s.readReg64 .x0 + 0#64) 8 = true
      simpa only [BitVec.add_zero] using entry.indexReadable
    · change (s.pc, some (s.readReg64 .x0 + 0#64, 8)) = _
      rw [pc, BitVec.add_zero]
      simp [eventAt]
    rw [h0]
    refine .next (by change _ < 6; decide) loaded live aPC trivial ?_ ?_
    · change (a.pc, none) = _
      rw [aPC]
      rfl
    rw [h1]
    refine .next (by change _ < 6; decide) loaded live bPC hField ?_ ?_
    · change (b.pc, some (b.readReg64 .x1 + BitVec.ofNat 64 layout.reventsOffset, 2)) = _
      rw [bPC, fieldAddr]
      rfl
    rw [h2]
    refine .next (by change _ < 6; decide) loaded live cPC ?_ ?_ ?_
    · change c.mem.canWrite (c.readReg64 .x2 + 0#64) 8 = true
      simpa only [BitVec.add_zero] using hOut
    · change (c.pc, some (c.readReg64 .x2 + 0#64, 8)) = _
      rw [cPC, BitVec.add_zero, outAddr]
      rfl
    rw [h3]
    refine .next (by change _ < 6; decide) written live dPC trivial ?_ ?_
    · change (d.pc, none) = _
      rw [dPC]
      rfl
    rw [h4]
    refine .next (by change _ < 6; decide) written live ePC trivial ?_ (.done _)
    change (e.pc, none) = _
    rw [ePC]
    rfl
  · change ((program layout base).evalInst (instructions layout)[5]!
        ((program layout base).evalInst (instructions layout)[4]!
        ((program layout base).evalInst (instructions layout)[3]!
        ((program layout base).evalInst (instructions layout)[2]!
        ((program layout base).evalInst (instructions layout)[1]!
        ((program layout base).evalInst (instructions layout)[0]! s)))))).readReg64 .x0 = 0#64 ∧ _
    simp only [path, replay, h0, h1, h2, h3, h4]
    change (e.setPC (e.readReg64 .lr)).readReg64 .x0 = 0#64 ∧
      (e.setPC (e.readReg64 .lr)).mem = referenceMemory layout s ∧
      (e.setPC (e.readReg64 .lr)).pc = s.readReg64 .lr ∧
      (e.setPC (e.readReg64 .lr)).status = .Running ∧ (e.setPC (e.readReg64 .lr)).sp = s.sp
    refine ⟨?_, rfl, ?_, live, rfl⟩
    · simp only [e, read_setPC, read_advance, Reg.x0, read_write_gpr]
      rfl
    · simp only [a, b, c, d, e, pc_setPC, read_advance, read_setMem, Reg.x0, Reg.x1, Reg.lr, read_write_gpr]
      rfl

def finalState (layout : Layout) (base : BitVec 64) (s : State) : State :=
  replay layout base s path

theorem actual_steps (layout : Layout) (base : BitVec 64) (s : State) (entry : Entry layout base s) :
    StepsN (program layout base) path.length s (finalState layout base s) :=
  (execution layout base s entry).1.retires

theorem observed_steps (layout : Layout) (base : BitVec 64) (s : State) (entry : Entry layout base s) :
    Retires layout (program layout base) (callTrace layout base s) s (finalState layout base s) :=
  (execution layout base s entry).1.observed

set_option linter.unusedSimpArgs false in
theorem refinement (layout : Layout) (base : BitVec 64) (s : State) (entry : Entry layout base s) :
    let f := finalState layout base s
    f.readReg64 .x0 = 0#64 ∧ f.mem = referenceMemory layout s ∧
      f.pc = s.readReg64 .lr ∧ f.status = .Running ∧ f.sp = s.sp :=
  (execution layout base s entry).2

set_option linter.unusedSimpArgs false in
theorem step_deterministic (layout : Layout) (base : BitVec 64) {s left right : State}
    (a : Step (program layout base) s left) (b : Step (program layout base) s right) : left = right := by
  have noHooks (pc : BitVec 64) : (program layout base).externAt? pc = none := rfl
  cases a <;> cases b <;> simp_all [noHooks]

theorem steps_deterministic (layout : Layout) (base : BitVec 64) {n : Nat} {s left right : State}
    (a : StepsN (program layout base) n s left) (b : StepsN (program layout base) n s right) :
    left = right := by
  induction a generalizing right with
  | refl => cases b; rfl
  | step one rest ih =>
    cases b with
    | step other tail =>
      have same := step_deterministic layout base one other
      subst same
      exact ih tail

end Libp2p.ShellPollEvents.ARM64
