import Proofs.SeenDeliveredARM64Steps
import Models.SeenDelivered

namespace Libp2p.SeenDelivered.ARM64
open Arm64
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxRecDepth 5000

def roll (s : State) : List Nat → State
  | [] => s
  | i :: rest => roll (stepEffect s i) rest

@[simp] private theorem read_write_gpr (s : State) (x y : BitVec 5) (value : Word) :
    (s.writeReg64 (.gpr x) value).readReg64 (.gpr y) =
      if x = y ∧ x ≠ 31#5 then value else s.readReg64 (.gpr y) := by
  by_cases eq : x = y
  · subst y
    by_cases z : x = 31#5 <;> simp [State.readReg64, State.writeReg64, RegFile.read, RegFile.write, z]
  · have ne : y ≠ x := Ne.symm eq
    by_cases z : x = 31#5 <;> simp [State.readReg64, State.writeReg64, RegFile.read, RegFile.write, eq, ne, z]

@[simp] private theorem read_advance (s : State) (r : Reg) :
    s.advancePC.readReg64 r = s.readReg64 r := rfl
@[simp] private theorem read_flags (s : State) (r : Reg) (v : PState) :
    (s.setPState v).readReg64 r = s.readReg64 r := rfl
@[simp] private theorem read_pc (s : State) (r : Reg) (v : Word) :
    (s.setPC v).readReg64 r = s.readReg64 r := rfl
@[simp] private theorem pc_advance (s : State) : s.advancePC.pc = s.pc + 4#64 := rfl
@[simp] private theorem pc_flags (s : State) (v : PState) : (s.setPState v).pc = s.pc := rfl
@[simp] private theorem pc_set (s : State) (v : Word) : (s.setPC v).pc = v := rfl
@[simp] private theorem pc_gpr (s : State) (i : BitVec 5) (v : Word) :
    (s.writeReg64 (.gpr i) v).pc = s.pc := by
  by_cases zr : i = 31#5 <;> simp [State.writeReg64, zr]
@[simp] private theorem mem_advance (s : State) : s.advancePC.mem = s.mem := rfl
@[simp] private theorem mem_flags (s : State) (v : PState) : (s.setPState v).mem = s.mem := rfl
@[simp] private theorem mem_set (s : State) (v : Word) : (s.setPC v).mem = s.mem := rfl
@[simp] private theorem mem_gpr (s : State) (i : BitVec 5) (v : Word) :
    (s.writeReg64 (.gpr i) v).mem = s.mem := by
  by_cases zr : i = 31#5 <;> simp [State.writeReg64, zr]
@[simp] private theorem status_advance (s : State) : s.advancePC.status = s.status := rfl
@[simp] private theorem status_flags (s : State) (v : PState) : (s.setPState v).status = s.status := rfl
@[simp] private theorem status_set (s : State) (v : Word) : (s.setPC v).status = s.status := rfl
@[simp] private theorem status_gpr (s : State) (i : BitVec 5) (v : Word) :
    (s.writeReg64 (.gpr i) v).status = s.status := by
  by_cases zr : i = 31#5 <;> simp [State.writeReg64, zr]
@[simp] private theorem flags_advance (s : State) : s.advancePC.pstate = s.pstate := rfl
@[simp] private theorem pstate_set (s : State) (v : PState) : (s.setPState v).pstate = v := rfl

def Located (base : Word) (s : State) : List Nat → Prop
  | [] => True
  | i :: tail =>
    i < instructions.length ∧ s.pc = base + BitVec.ofNat 64 (4 * i) ∧
    permitted s instructions[i]! ∧ HasImage base s.mem ∧ s.status = .Running ∧
    Located base (stepEffect s i) tail

theorem Located.retirement {base : Word} {s : State} {path : List Nat}
    (h : Located base s path) :
    VarintLength.ARM64.StepsN (program base) path.length s (roll s path) := by
  induction path generalizing s with
  | nil => exact .refl _
  | cons i path ih =>
    obtain ⟨within, pc, permit, image, running, rest⟩ := h
    have wordBound : i < words.length := within
    have fetched := fetch_instruction image ⟨i, wordBound⟩
    have effect := instruction_effect base ⟨i, within⟩ s
    rw [getElem!_pos instructions i within] at permit
    have step : (program base).evalInst instructions[i] s = stepEffect s i := effect permit
    exact .step (.exec running (by simpa only [pc] using fetched))
      (by rw [step]; exact ih rest)

theorem roll_append (s : State) (front back : List Nat) :
    roll s (front ++ back) = roll (roll s front) back := by
  induction front generalizing s with
  | nil => rfl
  | cons i front ih => exact ih _

theorem Located.append {base : Word} {s : State} {front back : List Nat}
    (left : Located base s front) (right : Located base (roll s front) back) :
    Located base s (front ++ back) := by
  induction front generalizing s with
  | nil => exact right
  | cons i front ih =>
    obtain ⟨bound, pc, permit, image, live, next⟩ := left
    exact ⟨bound, pc, permit, image, live, ih next right⟩

private theorem store_image {base p : Word} {m : Memory} (v : Word)
    (loaded : HasImage base m)
    (disjoint : ∀ (i : Fin 14) (j : Fin 4) (k : Fin 8),
      base + BitVec.ofNat 64 (4 * i.val) + BitVec.ofNat 64 j.val ≠ p + BitVec.ofNat 64 k.val) :
    HasImage base (m.write64 p v) := by
  intro i
  obtain ⟨aligned, executable, word⟩ := loaded i
  have cell (j : Fin 4) := VarintLength.ARM64.write64_outside m p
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

@[simp] private theorem mem_mem (s : State) (m : Memory) : (s.setMem m).mem = m := rfl
@[simp] private theorem status_mem (s : State) (m : Memory) : (s.setMem m).status = s.status := rfl
@[simp] private theorem read_mem (s : State) (m : Memory) (r : Reg) :
    (s.setMem m).readReg64 r = s.readReg64 r := rfl

def observePath (s : State) : List Nat → List Observation
  | [] => []
  | site :: path =>
    (s.pc, accesses s instructions[site]!) :: observePath (stepEffect s site) path

theorem observe_append (s : State) (front back : List Nat) :
    observePath s (front ++ back) = observePath s front ++ observePath (roll s front) back := by
  induction front generalizing s with
  | nil => rfl
  | cons i tail ih => simp only [List.cons_append, observePath, roll, ih]

theorem Located.observed {base : Word} {s : State} {path : List Nat}
    (h : Located base s path) : ObservedRun base s (observePath s path) (roll s path) := by
  induction path generalizing s with
  | nil => exact .done _
  | cons i path ih =>
    obtain ⟨inside, pc, permit, image, running, rest⟩ := h
    have wordBound : i < words.length := inside
    have fetched := fetch_instruction image ⟨i, wordBound⟩
    rw [getElem!_pos instructions i inside] at permit
    simp only [observePath, roll, getElem!_pos instructions i inside]
    have effect := instruction_effect base ⟨i, inside⟩ s permit
    apply ObservedRun.next (ObservedStep.retire ⟨i, inside⟩ running (by simpa only [pc] using fetched) permit)
    rw [effect]
    exact ih rest

@[simp] private theorem pc_mem (s : State) (memory : Memory) :
    (s.setMem memory).pc = s.pc := rfl

@[simp] private theorem halfword_advance (s : State) : halfword s.advancePC = halfword s := rfl

private theorem count_positive {n : Nat} (fit : n + 1 < 2^64) :
    BitVec.ofNat 64 (n + 1) ≠ 0#64 := by
  intro zero
  have h := congrArg BitVec.toNat zero
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt fit] at h
  omega

private theorem reg_return (s : State) (v : Word) :
    (s.writeReg64 .x0 v).readReg64 .lr = s.readReg64 .lr := by
  simp [Reg.x0, Reg.lr]

private theorem pc_loop (base : Word) :
    base + 8#64 + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 + 18446744073709551596#64 =
      base + 8#64 := by
  simp only [BitVec.add_assoc]
  rfl

private def Result (base query : Word) (s : State) (path : List Nat) (value : Word) : Prop :=
  let f := roll s path
  Located base s path ∧
    observePath s path = projectedPath base query (s.readReg64 .x2) (s.readReg64 .x1) path ∧
    f.mem = s.mem.write64 (s.readReg64 .x2) value ∧
    f.pc = s.readReg64 .lr ∧ f.readReg64 .x0 = 0#64

private theorem miss_located (base : Word) (s : State)
    (pc : s.pc = base + 8) (running : s.status = .Running) (image : HasImage base s.mem)
    (zero : s.readReg64 .x3 = 0) (writeable : s.mem.canWrite (s.readReg64 .x2) 8 = true)
    (post : HasImage base (s.mem.write64 (s.readReg64 .x2) 0)) :
    Located base s [2,11,12,13] := by
  simp [Located, stepEffect, permitted, write, instructions, evalAddrMode,
    Reg.x0, Reg.x2, Reg.x3, BitVec.add_assoc, zero, writeable, pc, running, image, post]
  exact post

private theorem miss_result (base query : Word) (s : State)
    (pc : s.pc = base + 8) (running : s.status = .Running) (image : HasImage base s.mem)
    (zero : s.readReg64 .x3 = 0) (writeable : s.mem.canWrite (s.readReg64 .x2) 8 = true)
    (post : HasImage base (s.mem.write64 (s.readReg64 .x2) 0)) :
    Result base query s [2,11,12,13] 0 := by
  refine ⟨miss_located base s pc running image zero writeable post, ?_, ?_, ?_, ?_⟩
  all_goals simp [observePath, projectedPath, projected, accesses, stepEffect, roll, write,
    instructions, evalAddrMode, Reg.x0, Reg.x2, Reg.x3, Reg.lr, BitVec.add_assoc, zero, pc]

private theorem hit_located (base : Word) (s : State)
    (pc : s.pc = base + 8) (running : s.status = .Running) (image : HasImage base s.mem)
    (nz : s.readReg64 .x3 ≠ 0)
    (readable : s.mem.canRead (s.readReg64 .x1) 2 = true)
    (hit : (halfword s).setWidth 64 = s.readReg64 .x4)
    (writeable : s.mem.canWrite (s.readReg64 .x2) 8 = true)
    (post : HasImage base (s.mem.write64 (s.readReg64 .x2) 1)) :
    Located base s [2,3,4,5,8,9,10,12,13] := by
  simp only [Reg.x1] at readable
  have nonzero : s.readReg64 (.gpr 3#5) ≠ 0#64 := nz
  simp only [Reg.x4] at hit
  simp [Located, stepEffect, permitted, write, instructions, evalAddrMode,
    Reg.x0, Reg.x1, Reg.x2, Reg.x3, Reg.x4, Reg.x5, BitVec.add_assoc,
    ShellSize.ARM64.compare_zero, nonzero, readable, hit, writeable, pc, running, image, post]
  exact post

private theorem hit_result (base query : Word) (s : State)
    (pc : s.pc = base + 8) (running : s.status = .Running) (image : HasImage base s.mem)
    (nz : s.readReg64 .x3 ≠ 0) (readable : s.mem.canRead (s.readReg64 .x1) 2 = true)
    (hit : (halfword s).setWidth 64 = s.readReg64 .x4)
    (writeable : s.mem.canWrite (s.readReg64 .x2) 8 = true)
    (post : HasImage base (s.mem.write64 (s.readReg64 .x2) 1)) :
    Result base query s [2,3,4,5,8,9,10,12,13] 1 := by
  have nonzero : s.readReg64 (.gpr 3#5) ≠ 0#64 := nz
  have eq : (halfword s).setWidth 64 = s.readReg64 (.gpr 4#5) := hit
  refine ⟨hit_located base s pc running image nz readable hit writeable post, ?_, ?_, ?_, ?_⟩
  all_goals simp [observePath, projectedPath, projected, accesses, stepEffect, roll, write,
    instructions, evalAddrMode, Reg.x0, Reg.x1, Reg.x2, Reg.x3, Reg.x4, Reg.x5, Reg.lr,
    BitVec.add_assoc, ShellSize.ARM64.compare_zero, nonzero, eq, pc]

private def missSites := [2,3,4,5,6,7]

private theorem miss_front_located (base query : Word) (s : State) (slot : BitVec 16)
    (pc : s.pc = base + 8) (running : s.status = .Running) (image : HasImage base s.mem)
    (countNZ : s.readReg64 (.gpr 3#5) ≠ 0#64)
    (readable : s.mem.canRead (s.readReg64 (.gpr 1#5)) 2 = true)
    (hw : halfword s = slot) (hitSet : slot.setWidth 64 ≠ s.readReg64 (.gpr 4#5)) :
    Located base s missSites := by
  simp [missSites, Located, stepEffect, permitted, write, instructions, evalAddrMode,
      Reg.x0, Reg.x1, Reg.x2, Reg.x3, Reg.x4, Reg.x5, BitVec.add_assoc,
      ShellSize.ARM64.compare_zero, pc, running, image, countNZ, readable, hw, hitSet]

private theorem miss_front_pc (base query : Word) (s : State) (slot : BitVec 16)
    (pc : s.pc = base + 8) (running : s.status = .Running) (image : HasImage base s.mem)
    (countNZ : s.readReg64 (.gpr 3#5) ≠ 0#64)
    (readable : s.mem.canRead (s.readReg64 (.gpr 1#5)) 2 = true)
    (hw : halfword s = slot) (hitSet : slot.setWidth 64 ≠ s.readReg64 (.gpr 4#5)) :
    (roll s missSites).pc = base + 8 := by
  simp [roll, missSites, roll, stepEffect, write, Reg.x1, Reg.x3, Reg.x4, Reg.x5, pc,
    countNZ, hw, hitSet, ShellSize.ARM64.compare_zero]
  exact pc_loop base

private theorem miss_front_reg_mem (base query : Word) (s : State) (slot : BitVec 16)
    (pc : s.pc = base + 8) (running : s.status = .Running) (image : HasImage base s.mem)
    (countNZ : s.readReg64 (.gpr 3#5) ≠ 0#64)
    (readable : s.mem.canRead (s.readReg64 (.gpr 1#5)) 2 = true)
    (hw : halfword s = slot) (hitSet : slot.setWidth 64 ≠ s.readReg64 (.gpr 4#5)) :
    let t := roll s missSites
    t.mem = s.mem := by
  simp [roll, missSites, roll, stepEffect, write, Reg.x1, Reg.x2, Reg.x3, Reg.x4,
    Reg.x5, Reg.lr, countNZ, hw, hitSet, ShellSize.ARM64.compare_zero]

private theorem miss_front_reg_live (base query : Word) (s : State) (slot : BitVec 16)
    (pc : s.pc = base + 8) (running : s.status = .Running) (image : HasImage base s.mem)
    (countNZ : s.readReg64 (.gpr 3#5) ≠ 0#64)
    (readable : s.mem.canRead (s.readReg64 (.gpr 1#5)) 2 = true)
    (hw : halfword s = slot) (hitSet : slot.setWidth 64 ≠ s.readReg64 (.gpr 4#5)) :
    let t := roll s missSites
    t.status = s.status := by
  simp [roll, missSites, roll, stepEffect, write, Reg.x1, Reg.x2, Reg.x3, Reg.x4,
    Reg.x5, Reg.lr, countNZ, hw, hitSet, ShellSize.ARM64.compare_zero]

private theorem register_after_check (s : State) (r : Reg) :
    (stepEffect s 2).readReg64 r = s.readReg64 r := by
  simp only [stepEffect]
  split <;> rfl

private theorem register_after_jump (s : State) (r : Reg) :
    (stepEffect s 5).readReg64 r = s.readReg64 r := by
  simp only [stepEffect]
  split <;> rfl

private theorem register_after_compare (s : State) (r : Reg) :
    (stepEffect s 4).readReg64 r = s.readReg64 r := rfl

private theorem register_after_back (s : State) (r : Reg) :
    (stepEffect s 7).readReg64 r = s.readReg64 r := by
  exact read_pc s r (s.pc + (-20))

private theorem register_after_slot (s : State) (r : BitVec 5) :
    (stepEffect s 3).readReg64 (.gpr r) =
      if r = 5#5 then (halfword s).setWidth 64
      else if r = 1#5 then s.readReg64 .x1 + 2#64
      else s.readReg64 (.gpr r) := by
  simp only [stepEffect, read_advance, Reg.x1, Reg.x5, read_write_gpr]
  by_cases five : r = 5#5
  · subst r
    simp
  by_cases one : r = 1#5
  · subst r
    simp
  simp [five, one, Ne.symm five, Ne.symm one]

private theorem register_after_decrement (s : State) (r : BitVec 5) :
    (stepEffect s 6).readReg64 (.gpr r) =
      if r = 3#5 then s.readReg64 .x3 - 1#64 else s.readReg64 (.gpr r) := by
  simp only [stepEffect, write, read_advance, Reg.x3, read_write_gpr]
  by_cases eq : r = 3#5
  · subst r
    simp
  simp [eq, Ne.symm eq]

private theorem miss_registers (s : State) :
    let t := roll s missSites
    t.readReg64 .x1 = s.readReg64 .x1 + 2 ∧ t.readReg64 .x2 = s.readReg64 .x2 ∧
    t.readReg64 .x3 = s.readReg64 .x3 - 1 ∧ t.readReg64 .x4 = s.readReg64 .x4 ∧
    t.readReg64 .lr = s.readReg64 .lr := by
  simp only [missSites, roll, Reg.x1, Reg.x2, Reg.x3, Reg.x4, Reg.lr,
    register_after_back, register_after_decrement, register_after_jump,
    register_after_compare, register_after_slot, register_after_check]
  simp

private theorem miss_front_regs (base query : Word) (s : State) (slot : BitVec 16)
    (pc : s.pc = base + 8) (running : s.status = .Running) (image : HasImage base s.mem)
    (countNZ : s.readReg64 (.gpr 3#5) ≠ 0#64)
    (readable : s.mem.canRead (s.readReg64 (.gpr 1#5)) 2 = true)
    (hw : halfword s = slot) (hitSet : slot.setWidth 64 ≠ s.readReg64 (.gpr 4#5)) :
    let t := roll s missSites
    t.mem = s.mem ∧ t.status = s.status ∧ t.readReg64 .x1 = s.readReg64 .x1 + 2 ∧
      t.readReg64 .x2 = s.readReg64 .x2 ∧ t.readReg64 .x3 = s.readReg64 .x3 - 1 ∧
      t.readReg64 .x4 = s.readReg64 .x4 ∧ t.readReg64 .lr = s.readReg64 .lr := by
  exact ⟨miss_front_reg_mem base query s slot pc running image countNZ readable hw hitSet,
    miss_front_reg_live base query s slot pc running image countNZ readable hw hitSet,
    miss_registers s⟩

private theorem miss_front_observe (base query : Word) (s : State) (slot : BitVec 16)
    (pc : s.pc = base + 8) (running : s.status = .Running) (image : HasImage base s.mem)
    (countNZ : s.readReg64 (.gpr 3#5) ≠ 0#64)
    (readable : s.mem.canRead (s.readReg64 (.gpr 1#5)) 2 = true)
    (hw : halfword s = slot) (hitSet : slot.setWidth 64 ≠ s.readReg64 (.gpr 4#5)) :
    observePath s missSites = projectedPath base query (s.readReg64 .x2) (s.readReg64 .x1) missSites := by
  simp [missSites, observePath, projectedPath, projected, accesses,
    stepEffect, roll, permitted, write, instructions, evalAddrMode, Reg.x1,
    Reg.x3, Reg.x4, Reg.x5, BitVec.add_assoc, ShellSize.ARM64.compare_zero,
    pc, running, image, countNZ, readable, hw, hitSet]

private theorem miss_front (base query : Word) (s : State) (slot : BitVec 16)
    (pc : s.pc = base + 8) (running : s.status = .Running) (image : HasImage base s.mem)
    (countNZ : s.readReg64 (.gpr 3#5) ≠ 0#64)
    (readable : s.mem.canRead (s.readReg64 (.gpr 1#5)) 2 = true)
    (hw : halfword s = slot) (hitSet : slot.setWidth 64 ≠ s.readReg64 (.gpr 4#5)) :
    let t := roll s missSites
    Located base s missSites ∧
      observePath s missSites = projectedPath base query (s.readReg64 .x2) (s.readReg64 .x1) missSites ∧
      t.pc = base + 8 ∧ t.mem = s.mem ∧ t.status = s.status ∧
      t.readReg64 .x1 = s.readReg64 .x1 + 2 ∧ t.readReg64 .x2 = s.readReg64 .x2 ∧
      t.readReg64 .x3 = s.readReg64 .x3 - 1 ∧ t.readReg64 .x4 = s.readReg64 .x4 ∧
      t.readReg64 .lr = s.readReg64 .lr := by
  exact ⟨miss_front_located base query s slot pc running image countNZ readable hw hitSet, miss_front_observe base query s slot pc running image countNZ readable hw hitSet,
    miss_front_pc base query s slot pc running image countNZ readable hw hitSet, miss_front_regs base query s slot pc running image countNZ readable hw hitSet⟩

private theorem projected_miss (base query output table : Word) (back : List Nat) :
    projectedPath base query output table (missSites ++ back) =
      projectedPath base query output table missSites ++
        projectedPath base query output (table + 2) back := by
  simp [missSites, projectedPath]

set_option maxHeartbeats 10000000 in
theorem scan_path (base query : Word) (s : State) (entries : List (BitVec 16))
    (pc : s.pc = base + 8) (running : s.status = .Running)
    (image : HasImage base s.mem) (table : TableAt s.mem (s.readReg64 .x1) entries)
    (count : s.readReg64 .x3 = BitVec.ofNat 64 entries.length)
    (cap : entries.length < 2^64)
    (writeable : s.mem.canWrite (s.readReg64 .x2) 8 = true)
    (disjoint : ∀ (i : Fin 14) (j : Fin 4) (k : Fin 8),
      base + BitVec.ofNat 64 (4 * i.val) + BitVec.ofNat 64 j.val ≠
        s.readReg64 .x2 + BitVec.ofNat 64 k.val) :
    let path := scanSites (s.readReg64 .x4) entries
    let f := roll s path
    Located base s path ∧
      observePath s path =
        projectedPath base query (s.readReg64 .x2) (s.readReg64 .x1) path ∧
      f.mem = s.mem.write64 (s.readReg64 .x2) (membership (s.readReg64 .x4) entries) ∧
      f.pc = s.readReg64 .lr ∧ f.readReg64 .x0 = 0#64 := by
  induction entries generalizing s with
  | nil =>
    exact miss_result base query s pc running image count writeable (store_image 0 image disjoint)
  | cons slot rest ih =>
    have countNZ : s.readReg64 .x3 ≠ 0#64 := by rw [count]; exact count_positive cap
    obtain ⟨value, readable, tail⟩ := table
    have hw : halfword s = slot := value
    simp only [Reg.x3] at countNZ
    simp only [Reg.x1] at readable
    by_cases hit : slot.zeroExtend 64 = s.readReg64 .x4
    · have same : (halfword s).setWidth 64 = s.readReg64 .x4 := by rw [hw]; exact hit
      have result := hit_result base query s pc running image countNZ readable same writeable
        (store_image 1 image disjoint)
      simpa only [scanSites, membership_cons, if_pos hit, Result] using result
    · have hitSet : slot.setWidth 64 ≠ s.readReg64 (.gpr 4#5) := hit
      let front := missSites
      let t := roll s front
      obtain ⟨frontLocated, frontObs, hpc, hm, hr, hx1, hx2, hx3, hx4, hlr⟩ :=
        miss_front base query s slot pc running image countNZ readable hw hitSet
      have next := ih t hpc (hr.trans running) (by rwa [hm])
        (by rwa [hm, hx1]) (by
          rw [hx3, count, List.length_cons, BitVec.ofNat_add]
          exact BitVec.add_sub_cancel _ _)
        (by simp only [List.length_cons] at cap; omega)
        (by rwa [hm, hx2]) (by rwa [hx2])
      dsimp only at next ⊢
      rw [scanSites, if_neg hit, roll_append, membership_cons, if_neg hit]
      change Located base s (front ++ _) ∧ _
      have path_eq : scanSites (t.readReg64 .x4) rest = scanSites (s.readReg64 .x4) rest := by rw [hx4]
      rw [path_eq] at next
      obtain ⟨loc, obs, finalMem, finalPc, result⟩ := next
      refine ⟨frontLocated.append loc, ?_, ?_, finalPc.trans hlr, result⟩
      · change observePath s (missSites ++ _) = _
        rw [observe_append, frontObs, obs, hx1, hx2]
        exact (projected_miss _ _ _ _ _).symm
      · rwa [hm, hx2, hx4] at finalMem

open Libp2p.VarintLength.ARM64 (ambient)

private theorem no_callee_reg (s : State) (i : Nat) (r : BitVec 5)
    (saved : r ∉ ([0, 1, 3, 4, 5] : List (BitVec 5))) :
    (stepEffect s i).readReg64 (.gpr r) = s.readReg64 (.gpr r) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at saved
  change r ≠ 0#5 ∧ r ≠ 1#5 ∧ r ≠ 3#5 ∧ r ≠ 4#5 ∧ r ≠ 5#5 at saved
  unfold stepEffect
  split <;> try split
  all_goals simp [ARM64.load, ARM64.write, Reg.x0, Reg.x1, Reg.x3, Reg.x4, Reg.x5, State.advancePC, State.setPC, State.setPState,
    State.setMem, State.readReg64, State.writeReg64, RegFile.write, RegFile.read, *,
    saved.1, saved.2.1, saved.2.2.1, saved.2.2.2.1,
    saved.2.2.2.2]

private theorem ambient_reg (s : State) (r : BitVec 5) (value : Word) :
    ambient (s.writeReg64 (.gpr r) value) = ambient s := by
  by_cases zr : r = 31#5 <;> simp [ambient, State.writeReg64, zr]

private theorem ambient_step (s : State) (i : Nat) : ambient (stepEffect s i) = ambient s := by
  have adv (st : State) : ambient st.advancePC = ambient st := rfl
  have pc (st : State) (v : Word) : ambient (st.setPC v) = ambient st := rfl
  have flags (st : State) (v : PState) : ambient (st.setPState v) = ambient st := rfl
  have memory (st : State) (v : Memory) : ambient (st.setMem v) = ambient st := rfl
  unfold stepEffect
  split <;> try split
  all_goals simp [ARM64.load, ARM64.write, Reg.x0, Reg.x1, Reg.x3, Reg.x4, Reg.x5,
    adv, pc, flags, memory, ambient_reg]

theorem abi_roll (s : State) (path : List Nat) :
    ambient (roll s path) = ambient s ∧
    ∀ r : BitVec 5, r ∉ ([0, 1, 3, 4, 5] : List (BitVec 5)) →
      (roll s path).readReg64 (.gpr r) = s.readReg64 (.gpr r) := by
  induction path generalizing s with
  | nil => exact ⟨rfl, fun _ _ => rfl⟩
  | cons i path ih =>
    exact ⟨(ih _).1.trans (ambient_step s i), fun r saved =>
      ((ih _).2 r saved).trans (no_callee_reg s i r saved)⟩

def callSites (s : State) (slots : List (BitVec 16)) : List Nat :=
  0 :: 1 :: scanSites (s.mem.read64 (s.readReg64 .x0)) slots

theorem full_path {base : Word} {s : State} {slots : List (BitVec 16)}
    (entry : CallBoundary base s slots) :
    let path := callSites s slots
    let f := roll s path
    Located base s path ∧ observePath s path = events base s slots ∧
      f.mem = s.mem.write64 (s.readReg64 .x2) (membership (s.mem.read64 (s.readReg64 .x0)) slots) ∧
      f.pc = s.readReg64 .lr ∧ f.readReg64 .x0 = 0#64 ∧ ambient f = ambient s ∧
      ∀ r : BitVec 5, r ∉ ([0,1,3,4,5] : List (BitVec 5)) →
        f.readReg64 (.gpr r) = s.readReg64 (.gpr r) := by
  let init := [0,1]
  let t := roll s init
  have atEntry := entry.start
  have readCount : s.mem.canRead (s.readReg64 (.gpr 0#5) + 8#64) 8 = true := entry.readCount
  have readPeer := entry.readPeer
  have running := entry.running
  have image := entry.code
  have first : Located base s init := by
    simp [init, Located, stepEffect, instructions, permitted, evalAddrMode, load, write,
      Reg.x0, Reg.x3, BitVec.add_assoc, atEntry, readCount, readPeer, running, image]
  have initial : t.pc = base + 8 ∧ t.mem = s.mem ∧ t.status = .Running ∧
      t.readReg64 .x1 = s.readReg64 .x1 ∧ t.readReg64 .x2 = s.readReg64 .x2 ∧
      t.readReg64 .x3 = s.mem.read64 (s.readReg64 .x0 + 8) ∧
      t.readReg64 .x4 = s.mem.read64 (s.readReg64 .x0) ∧ t.readReg64 .lr = s.readReg64 .lr := by
    simp [t, init, roll, stepEffect, load, write, Reg.x0, Reg.x1, Reg.x2, Reg.x3, Reg.x4,
      Reg.lr, BitVec.add_assoc, atEntry, running]
  obtain ⟨pc, mem, live, table, output, count, key, link⟩ := initial
  have fits : slots.length < 2 ^ 64 := by
    have bounded := entry.layout.countFits
    unfold capacity at bounded
    omega
  have scan := scan_path base (s.readReg64 .x0) t slots pc live (by rwa [mem])
    (by rw [mem, table]; exact entry.ownsRecords) (count.trans entry.countHeader) fits
    (by rw [mem, output]; exact entry.writeResult) (by rw [output]; exact entry.separateCode)
  dsimp only at scan ⊢
  obtain ⟨localPath, observations, finalMem, finalPc, status⟩ := scan
  have changeKey : scanSites (t.readReg64 .x4) slots = scanSites (s.mem.read64 (s.readReg64 .x0)) slots := by rw [key]
  rw [changeKey] at localPath observations finalMem finalPc status
  let body := scanSites (s.mem.read64 (s.readReg64 .x0)) slots
  change Located base s (init ++ body) ∧ _
  have preserves := abi_roll s (init ++ body)
  refine ⟨first.append localPath, ?_, ?_, ?_, ?_, preserves.1, preserves.2⟩
  · change observePath s (init ++ body) = _
    rw [observe_append, observations, output, table]
    simp [init, observePath, events, projectedPath, projected, stepEffect,
      accesses, instructions, evalAddrMode, load, write, Reg.x0, Reg.x3, atEntry, BitVec.add_assoc]
  · change (roll s (init ++ body)).mem = _
    rw [roll_append, finalMem, mem, output, key]
  · change (roll s (init ++ body)).pc = _
    rw [roll_append, finalPc, link]
  · change (roll s (init ++ body)).readReg64 .x0 = _
    rw [roll_append, status]

end Libp2p.SeenDelivered.ARM64
