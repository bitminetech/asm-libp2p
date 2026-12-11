import Requirements.ActionShrinkARM64
import Proofs.ShellSizeARM64Steps
import Proofs.ActionShrinkReference
import Proofs.VarintLengthARM64Concurrency

namespace Libp2p.ActionShrink.ARM64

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
    (disjoint : ∀ (i : Fin 9) (j : Fin 4) (k : Fin 8),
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
inductive Ready (base request action count : BitVec 64) : State → List Nat → Prop
  | done (s : State) : Ready base request action count s []
  | next {s : State} {i : Nat} {rest : List Nat}
      (bound : i < (words).length) (loaded : HasImage base s.mem)
      (running : s.status = .Running) (pc : s.pc = base + BitVec.ofNat 64 (4 * i))
      (grant : accessGranted s (instructions)[i]!)
      (event : observe s (instructions)[i]! = eventAt base request action count i)
      (ready : Ready base request action count ((program base).evalInst (instructions)[i]! s) rest) :
      Ready base request action count s (i :: rest)

/-- A proved path yields a trace of actual pinned-model fetch/execute steps. -/
theorem Ready.retires {base request action count : BitVec 64} {s : State} {indices : List Nat}
    (ready : Ready base request action count s indices) :
    StepsN (program base) indices.length s (replay base s indices) := by
  induction ready with
  | done => exact .refl _
  | @next s i rest bound loaded running pc _ _ _ ih =>
    refine .step (.exec running ?_) ih
    rw [pc]
    have bound' : i < (instructions).length := bound
    simpa only [getElem!_pos (instructions) i bound'] using fetch_instruction loaded ⟨i, bound⟩


theorem Ready.observed {base request action count : BitVec 64} {s : State} {indices : List Nat}
    (ready : Ready base request action count s indices) :
    Retires (program base) (indices.map (eventAt base request action count)) s (replay base s indices) := by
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
    (mem : Memory) (loaded : HasImage base mem) (addr v : BitVec 64)
    (state : ∀ i : Fin 8, StateByte s (addr + BitVec.ofNat 64 i.val)) :
    HasImage base (mem.write64 addr v) := by
  apply write64_loaded _ loaded
  intro i j k eq
  apply (entry.stateOwned _ (state k)).1
  exact ⟨⟨4 * i.val + j.val, by omega⟩, by
    simpa [BitVec.ofNat_add, BitVec.add_assoc] using eq.symm⟩

theorem load (base : BitVec 64) (s : State) (rd : Reg) (ptr : BitVec 5)
    (grant : s.mem.canRead (s.readReg64 (.gpr ptr) + 0#64) 8 = true) :
    (program base).evalInst (.ldr .W64 .X64 false rd (.Offset (.gpr ptr) 0)) s =
      (s.writeReg64 rd (s.mem.read64 (s.readReg64 (.gpr ptr) + 0#64))).advancePC := by
  change (if !s.mem.canRead (s.readReg64 (.gpr ptr) + 0#64) 8 then _ else _) = _
  rw [grant]
  rfl

theorem store (base : BitVec 64) (s : State) (rd : Reg) (ptr : BitVec 5)
    (grant : s.mem.canWrite (s.readReg64 (.gpr ptr) + 0#64) 8 = true) :
    (program base).evalInst (.str .X64 rd (.Offset (.gpr ptr) 0)) s =
      (s.setMem (s.mem.write64 (s.readReg64 (.gpr ptr) + 0#64) (s.readReg64 rd))).advancePC := by
  change (if !s.mem.canWrite (s.readReg64 (.gpr ptr) + 0#64) 8 then _ else _) = _
  rw [grant]
  rfl

private theorem sub_value (x y : BitVec 64) : (evalAddSub .W64 .SUB x y none).1 = x - y := by
  change (1#65 + ((~~~y).setWidth 65 + x.setWidth 65)).setWidth 64 = _
  rw [BitVec.setWidth_add _ _ (by decide), BitVec.setWidth_add _ _ (by decide)]
  simp only [BitVec.setWidth_setWidth_of_le _ (by decide : 64 ≤ 65)]
  rw [BitVec.setWidth_not (by decide), BitVec.setWidth_eq, BitVec.sub_eq_add_neg, BitVec.neg_eq_not_add]
  ac_rfl

private theorem subtract (base : BitVec 64) (s : State) (dst src rhs : Reg) :
    (program base).evalInst (.addSubShift .W64 .SUB dst src rhs .LSL 0) s =
      (s.writeReg64 dst (s.readReg64 src - s.readReg64 rhs)).advancePC := by
  change (s.writeReg64 dst
    (evalAddSub .W64 .SUB (s.readReg64 src) (s.readReg64 rhs <<< 0) none).1).advancePC = _
  rw [BitVec.shiftLeft_zero, sub_value]

def finalState (base : BitVec 64) (s : State) : State := replay base s path

set_option linter.unusedSimpArgs false in
set_option linter.unnecessarySimpa false in
theorem execution (base : BitVec 64) (s : State) (entry : Entry base s) :
    Ready base (s.readReg64 .x0) (s.readReg64 .x1) (s.readReg64 .x2) s path ∧
    let f := finalState base s
    f.readReg64 .x0 = 0#64 ∧ f.mem = referenceMemory s ∧
      f.pc = s.readReg64 .lr ∧ f.status = .Running ∧ f.sp = s.sp ∧ ambient f = ambient s ∧
      (∀ i : BitVec 5, i ∉ [0#5, 9#5, 10#5, 11#5] → f.readReg64 (.gpr i) = s.readReg64 (.gpr i)) := by
  let v := fields s
  let a := (s.writeReg64 x9 v.requested).advancePC
  let b := (a.writeReg64 x10 v.size).advancePC
  let c := (b.writeReg64 x11 v.count).advancePC
  let d := (c.writeReg64 x10 (v.size - v.requested)).advancePC
  let e := (d.writeReg64 x11 (reference v).count).advancePC
  let f := (e.setMem (sizeMemory s)).advancePC
  let g := (f.setMem (referenceMemory s)).advancePC
  let h := (g.writeReg64 .x0 0).advancePC
  have live := entry.running
  have pc := entry.pc
  have grant0 : s.mem.canRead (s.readReg64 .x0 + 0#64) 8 = true := by
    simpa only [BitVec.add_zero] using entry.requestReadable
  have step0 : (program base).evalInst instructions[0]! s = a := by
    change (program base).evalInst (.ldr .W64 .X64 false x9 (.Offset (.gpr 0) 0)) s = _
    rw [load base s x9 0 grant0, BitVec.add_zero]
    rfl
  have grant1 : a.mem.canRead (a.readReg64 .x1 + 0#64) 8 = true := by
    simpa only [BitVec.add_zero] using entry.sizeReadable
  have step1 : (program base).evalInst instructions[1]! a = b := by
    change (program base).evalInst (.ldr .W64 .X64 false x10 (.Offset (.gpr 1) 0)) a = _
    rw [load base a x10 1 grant1, BitVec.add_zero]
    rfl
  have grant2 : b.mem.canRead (b.readReg64 .x2 + 0#64) 8 = true := by
    simpa only [BitVec.add_zero] using entry.countReadable
  have step2 : (program base).evalInst instructions[2]! b = c := by
    change (program base).evalInst (.ldr .W64 .X64 false x11 (.Offset (.gpr 2) 0)) b = _
    rw [load base b x11 2 grant2, BitVec.add_zero]
    rfl
  have step3 : (program base).evalInst instructions[3]! c = d := by
    change (program base).evalInst (.addSubShift .W64 .SUB x10 x10 x9 .LSL 0) c = _
    rw [subtract]
    rfl
  have step4 : (program base).evalInst instructions[4]! d = e := by
    change (program base).evalInst (.addSubShift .W64 .SUB x11 x11 x10 .LSL 0) d = _
    rw [subtract]
    change (d.writeReg64 x11 (v.count - (v.size - v.requested))).advancePC = _
    rw [reference_count]
  have grant5 : e.mem.canWrite (e.readReg64 .x1 + 0#64) 8 = true := by
    simpa only [BitVec.add_zero] using entry.sizeWritable
  have grant6 : f.mem.canWrite (f.readReg64 .x2 + 0#64) 8 = true := by
    change (sizeMemory s).canWrite (s.readReg64 .x2 + 0#64) 8 = true
    simpa only [BitVec.add_zero, sizeMemory, Memory.write64, Memory.canWrite, write8_allPerm]
      using entry.countWritable
  have step5 : (program base).evalInst instructions[5]! e = f := by
    change (program base).evalInst (.str .X64 x9 (.Offset (.gpr 1) 0)) e = _
    rw [store base e x9 1 grant5, BitVec.add_zero]
    rfl
  have step6 : (program base).evalInst instructions[6]! f = g := by
    change (program base).evalInst (.str .X64 x11 (.Offset (.gpr 2) 0)) f = _
    rw [store base f x11 2 grant6, BitVec.add_zero]
    rfl
  have step7 : (program base).evalInst instructions[7]! g = h := rfl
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
  have gPC : g.pc = base + 28 := by
    change f.pc + 4 = _
    rw [fPC, BitVec.add_assoc]
    rfl
  have hPC : h.pc = base + 32 := by
    change g.pc + 4 = _
    rw [gPC, BitVec.add_assoc]
    rfl
  have low : HasImage base (sizeMemory s) :=
    preserve_code base s entry s.mem entry.loaded _ _ (fun i => .inl ⟨i, rfl⟩)
  have high : HasImage base (referenceMemory s) :=
    preserve_code base s entry (sizeMemory s) low _ _ (fun i => .inr ⟨i, rfl⟩)
  constructor
  · unfold path
    refine .next (by decide) entry.loaded live (by simpa using pc) grant0 ?_ ?_
    · change (s.pc, some (s.readReg64 .x0 + 0#64, 8)) = _
      simp [pc, eventAt]
    rw [step0]
    refine .next (by decide) entry.loaded live (by simpa using aPC) grant1 ?_ ?_
    · change (a.pc, some (a.readReg64 .x1 + 0#64, 8)) = _
      rw [aPC, BitVec.add_zero]
      rfl
    rw [step1]
    refine .next (by decide) entry.loaded live (by simpa using bPC) grant2 ?_ ?_
    · change (b.pc, some (b.readReg64 .x2 + 0#64, 8)) = _
      rw [bPC, BitVec.add_zero]
      rfl
    rw [step2]
    refine .next (by decide) entry.loaded live (by simpa using cPC) trivial ?_ ?_
    · change (c.pc, none) = _
      rw [cPC]
      rfl
    rw [step3]
    refine .next (by decide) entry.loaded live (by simpa using dPC) trivial ?_ ?_
    · change (d.pc, none) = _
      rw [dPC]
      rfl
    rw [step4]
    refine .next (by decide) entry.loaded live (by simpa using ePC) grant5 ?_ ?_
    · change (e.pc, some (e.readReg64 .x1 + 0#64, 8)) = _
      rw [ePC, BitVec.add_zero]
      rfl
    rw [step5]
    refine .next (by decide) low live (by simpa using fPC) grant6 ?_ ?_
    · change (f.pc, some (f.readReg64 .x2 + 0#64, 8)) = _
      rw [fPC, BitVec.add_zero]
      rfl
    rw [step6]
    refine .next (by decide) high live (by simpa using gPC) trivial ?_ ?_
    · change (g.pc, none) = _
      rw [gPC]
      rfl
    rw [step7]
    refine .next (by decide) high live (by simpa using hPC) trivial ?_ (.done _)
    · change (h.pc, none) = _
      rw [hPC]
      rfl
  · dsimp only [finalState, path, replay]
    rw [step0, step1, step2, step3, step4, step5, step6, step7]
    rw [show (program base).evalInst instructions[8]! h = h.setPC (h.readReg64 .lr) from rfl]
    refine ⟨rfl, rfl, rfl, live, rfl, rfl, ?_⟩
    intro i keep
    have k0 : i ≠ 0#5 := by simp_all
    have k9 : i ≠ 9#5 := by simp_all
    have k10 : i ≠ 10#5 := by simp_all
    have k11 : i ≠ 11#5 := by simp_all
    simp [h, g, f, e, d, c, b, a, x9, x10, x11, Reg.x0, Ne.symm k0,
      Ne.symm k9, Ne.symm k10, Ne.symm k11]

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
      (∀ i : BitVec 5, i ∉ [0#5, 9#5, 10#5, 11#5] → f.readReg64 (.gpr i) = s.readReg64 (.gpr i)) :=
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

end Libp2p.ActionShrink.ARM64
