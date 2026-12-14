import Proofs.IpCountARM64Steps

namespace Libp2p.IpCount.ARM64
open Arm64

def roll (s : State) : List Nat → State
  | [] => s
  | i :: rest => roll (stepEffect s i) rest

def loopKey (s : State) : Key := ⟨s.readReg64 .x5,s.readReg64 .x9,s.readReg64 .x10⟩

structure LoopView (s : State) where
  pc : Word := s.pc
  state : Word := s.readReg64 .x0
  output : Word := s.readReg64 .x2
  cursor : Word := s.readReg64 .x3
  count : Word := s.readReg64 .x4
  peer : Key := loopKey s
  total : Word := s.readReg64 .x6

abbrev view (s : State) : LoopView s := {}

def record (s : State) : Entry :=
  let address := (view s).state + (view s).cursor
  ⟨s.mem.read32 (address + 4#64), ⟨s.mem.read64 (address + 96#64), s.mem.read64 (address + 104#64), s.mem.read64 (address + 112#64)⟩⟩

structure Segment where
  sites : List Nat
  resume : Bool
  pcDelta : Word
  cursor : Word
  count : Word
  total : Word

def scanSegment (s : State) : Segment :=
  let curr := view s
  if curr.count = 0#64 then ⟨[6], false, 72, curr.cursor, 0, curr.total⟩
  else
    ⟨segmentSites curr.peer (record s), true, 0, curr.cursor + 184, curr.count - 1,
      curr.total + (if qualifies curr.peer (record s) then 1 else 0)⟩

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

set_option maxHeartbeats 6000000 in
set_option linter.unusedSimpArgs false in
/-- Each public scan decision advances the same key arguments, remaining count, and byte cursor as its exact ARM64 path. -/
theorem segment_effect (s : State) :
    let part := scanSegment s
    let t := roll s part.sites
    t.pc = s.pc + part.pcDelta ∧ t.mem = s.mem ∧ t.status = s.status ∧
    t.readReg64 .x0 = s.readReg64 .x0 ∧ t.readReg64 .x2 = s.readReg64 .x2 ∧
    t.readReg64 .x3 = part.cursor ∧ t.readReg64 .x4 = part.count ∧
    loopKey t = loopKey s ∧ t.readReg64 .x6 = part.total := by
  dsimp only [scanSegment, view, record, segmentSites, loopKey]
  split <;> (try split) <;> (try split) <;> (try split) <;> (try split)
  all_goals dsimp only
  all_goals simp only [Reg.x0, Reg.x3, Reg.x4, Reg.x5, Reg.x6, Reg.x9, Reg.x10, BitVec.add_assoc] at *
  all_goals simp [List.append, roll, stepEffect, load, write, beq_iff_eq,
      Reg.x0, Reg.x2, Reg.x3, Reg.x4, Reg.x5, Reg.x6, Reg.x7, Reg.x8, Reg.x9, Reg.x10, loopKey, BitVec.add_assoc,
      qualifies, ShellSize.ARM64.compare_zero, ShellAddress.ARM64.compare32_zero,
      BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), *]
  all_goals simp [qualifies, *] at *

/-- Each exact fetched site has its addressed byte range available. -/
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

set_option maxHeartbeats 12000000 in
set_option linter.unusedSimpArgs false in
theorem segment_located (base : Word) (s : State) (pc : s.pc = base + 24#64)
    (running : s.status = .Running) (image : HasImage base s.mem)
    (phase : s.mem.canRead (s.readReg64 .x0 + s.readReg64 .x3 + 4#64) 4 = true)
    (peerField : s.mem.canRead (s.readReg64 .x0 + s.readReg64 .x3 + 96#64) 8 = true)
    (peerHigh : s.mem.canRead (s.readReg64 .x0 + s.readReg64 .x3 + 104#64) 8 = true)
    (peerFamily : s.mem.canRead (s.readReg64 .x0 + s.readReg64 .x3 + 112#64) 8 = true) :
    Located base s (scanSegment s).sites := by
  dsimp only [scanSegment, view, record, segmentSites, loopKey]
  split <;> (try split) <;> (try split) <;> (try split) <;> (try split)
  all_goals dsimp only
  all_goals simp only [Reg.x0, Reg.x3, Reg.x4, Reg.x5, Reg.x6, Reg.x9, Reg.x10, BitVec.add_assoc] at *
  all_goals simp [Located, List.append, stepEffect, load, write, beq_iff_eq,
      instructions, permitted, evalAddrMode,
      Reg.x0, Reg.x2, Reg.x3, Reg.x4, Reg.x5, Reg.x6, Reg.x7, Reg.x8, Reg.x9, Reg.x10, loopKey, BitVec.add_assoc,
      qualifies, ShellSize.ARM64.compare_zero, ShellAddress.ARM64.compare32_zero,
      BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), *]

def setupSites : List Nat := [0, 1, 2, 3, 4, 5]
def returnSites : List Nat := [24, 25, 26]

theorem setup_located (base : Word) (s : State) (pc : s.pc = base)
    (running : s.status = .Running) (image : HasImage base s.mem)
    (offset : s.mem.canRead (s.readReg64 .x0 + 1328#64) 8 = true)
    (count : s.mem.canRead (s.readReg64 .x0 + 1336#64) 8 = true)
    (peer : s.mem.canRead (s.readReg64 .x1) 8 = true)
    (high : s.mem.canRead (s.readReg64 .x1 + 8#64) 8 = true)
    (family : s.mem.canRead (s.readReg64 .x1 + 16#64) 8 = true) :
    Located base s setupSites := by
  simp [setupSites, Located, stepEffect, load, write, instructions, permitted,
    evalAddrMode, Reg.x0, Reg.x1, Reg.x3, Reg.x4, Reg.x5, Reg.x9, Reg.x10, BitVec.add_assoc, *]

theorem setup_effect (s : State) :
    let t := roll s setupSites
    t.pc = s.pc + 24#64 ∧ t.mem = s.mem ∧ t.status = s.status ∧
    t.readReg64 .x0 = s.readReg64 .x0 ∧ t.readReg64 .x2 = s.readReg64 .x2 ∧
    t.readReg64 .x3 = s.mem.read64 (s.readReg64 .x0 + 1328#64) ∧
    t.readReg64 .x4 = s.mem.read64 (s.readReg64 .x0 + 1336#64) ∧
    loopKey t = readKey s ∧
    t.readReg64 .x6 = 0#64 := by
  simp [setupSites, loopKey, readKey, roll, stepEffect, load, write, Reg.x0, Reg.x1, Reg.x2, Reg.x3,
    Reg.x4, Reg.x5, Reg.x6, Reg.x9, Reg.x10, BitVec.add_assoc]

private theorem store_image {base p : Word} {m : Memory} (v : Word)
    (loaded : HasImage base m)
    (disjoint : ∀ (i : Fin 27) (j : Fin 4) (k : Fin 8),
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

theorem return_located (base : Word) (s : State) (pc : s.pc = base + 96#64)
    (running : s.status = .Running) (image : HasImage base s.mem)
    (out : s.mem.canWrite (s.readReg64 .x2) 8 = true)
    (splitCode : ∀ (i : Fin 27) (j : Fin 4) (k : Fin 8),
      base + BitVec.ofNat 64 (4 * i.val) + BitVec.ofNat 64 j.val ≠
        s.readReg64 .x2 + BitVec.ofNat 64 k.val) :
    Located base s returnSites := by
  have post := store_image (s.readReg64 .x6) image splitCode
  simp [returnSites, Located, stepEffect, write, instructions, permitted,
    evalAddrMode, Reg.x0, Reg.x2, Reg.x3, BitVec.add_assoc, *]

theorem return_effect (s : State) :
    let f := roll s returnSites
    f.mem = s.mem.write64 (s.readReg64 .x2) (s.readReg64 .x6) ∧
      f.pc = s.readReg64 .lr ∧ f.readReg64 .x0 = 0#64 ∧ f.status = s.status := by
  simp [returnSites, roll, stepEffect, write, Reg.x0, Reg.lr]

end Libp2p.IpCount.ARM64
