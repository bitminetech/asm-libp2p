import Requirements.WakeAtARM64
import Proofs.WakeAtReference
import Proofs.ShellSizeARM64Steps

namespace Libp2p.WakeAt.ARM64
open Arm64
open Libp2p.VarintLength.ARM64 (compareFlags compare_carry StepsN write64_outside ambient)

theorem loadWord (base : BitVec 64) (s : State) (dst src : Reg)
    (srcArg : src = .x0 ∨ src = .x1)
    (grant : s.mem.canRead (s.readReg64 src) 8 = true) :
    (program base).evalInst (.ldr .W64 .X64 false dst (.Offset src 0)) s =
      (s.writeReg64 dst (s.mem.read64 (s.readReg64 src))).advancePC := by
  rcases srcArg with rfl | rfl
  · simpa using Libp2p.ShellSize.ARM64.load base s dst 0 (by simpa using grant)
  · change (if !s.mem.canRead (s.readReg64 .x1 + 0) 8 then _ else _) = _
    simp [grant, Memory.readSized, State.writeReg]

theorem compareBranch (base : BitVec 64) (s : State) (supplied old : BitVec 64)
    (flags : s.pstate = compareFlags supplied old) :
    (program base).evalInst (.bCond .CS 8) s =
      if supplied < old then s.advancePC else s.setPC (s.pc + 8) := by
  change (if s.pstate.c then _ else _) = _
  rw [flags, compare_carry]
  by_cases less : supplied < old
  · simp [less, Nat.not_le_of_gt (BitVec.lt_def.mp less)]
  · simp [less, Nat.le_of_not_gt (fun h => less (BitVec.lt_def.mpr h))]

def replay (base : BitVec 64) (s : State) : List Nat → State
  | [] => s
  | i :: more => replay base ((program base).evalInst instructions[i]! s) more

def finalState (base : BitVec 64) (s : State) : State :=
  replay base s (path s)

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

private theorem preserve_code (base : BitVec 64) (s : State) (entry : Entry base s) (v : BitVec 64) :
    HasImage base (s.mem.write64 (s.readReg64 .x0) v) := by
  apply write64_loaded _ entry.loaded
  intro i j k
  let pos : Fin 28 := ⟨4 * i.val + j.val, by omega⟩
  have apart := Ne.symm (entry.codeSeparate k pos)
  simpa [pos, BitVec.ofNat_add, BitVec.add_assoc] using apart

private theorem retireAt {base : BitVec 64} {s : State} (i : Fin 7)
    (loaded : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = base + BitVec.ofNat 64 (4 * i.val)) :
    Step (program base) s ((program base).evalInst instructions[i.val]! s) := by
  apply Step.exec running
  rw [pc]
  have bound : i.val < instructions.length := i.isLt
  simpa only [getElem!_pos instructions i.val bound] using fetch_instruction loaded i

private theorem observeAt {base input output : BitVec 64} {s : State} (i : Fin 7)
    (loaded : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = base + BitVec.ofNat 64 (4 * i.val))
    (grant : accessGranted s instructions[i.val]!)
    (event : observe s instructions[i.val]! = eventAt base input output i.val) :
    ObservedStep (program base) s ((program base).evalInst instructions[i.val]! s)
      (eventAt base input output i.val) := by
  rw [← event]
  have bound : i.val < instructions.length := i.isLt
  rw [getElem!_pos instructions i.val bound] at grant ⊢
  apply ObservedStep.exec running _ (List.getElem_mem bound) grant
  rw [pc]
  exact fetch_instruction loaded i

set_option linter.unusedSimpArgs false in
theorem refinement (base : BitVec 64) (s : State) (entry : Entry base s) :
    let final := finalState base s
    StepsN (program base) (path s).length s final ∧ Retires (program base) (callTrace base s) s final ∧
      final.readReg64 .x0 = 0 ∧ final.pc = s.readReg64 .lr ∧ final.sp = s.sp ∧
      final.status = s.status ∧ final.trace = s.trace ∧ final.mem = referenceMemory s ∧
      ambient final = ambient s ∧
      (∀ i : BitVec 5, i ∉ [0#5, 2#5, 3#5] → final.readReg64 (.gpr i) = s.readReg64 (.gpr i)) := by
  let a := (s.writeReg64 x2 (proposed s)).advancePC
  let b := (a.writeReg64 x3 (current s)).advancePC
  let c := (b.setPState (compareFlags (proposed s) (current s))).advancePC
  have h0 : (program base).evalInst instructions[0]! s = a :=
    loadWord base s x2 .x1 (Or.inr rfl) entry.proposedReadable
  have h1 : (program base).evalInst instructions[1]! a = b :=
    loadWord base a x3 .x0 (Or.inl rfl) entry.currentReadable
  have h2 : (program base).evalInst instructions[2]! b = c :=
    Libp2p.ShellSize.ARM64.cmp base b x2 x3
  have h3 := compareBranch base c (proposed s) (current s) rfl
  have h3' : (program base).evalInst instructions[3]! c = _ := h3
  have aPC : a.pc = base + 4 := congrArg (· + 4) entry.pc
  have bPC : b.pc = base + 8 := by
    change a.pc + 4 = _
    rw [aPC, BitVec.add_assoc]
    rfl
  have cPC : c.pc = base + 12 := by
    change b.pc + 4 = _
    rw [bPC, BitVec.add_assoc]
    rfl
  have step0 : Step (program base) s a := by
    rw [← h0]
    exact retireAt 0 entry.loaded entry.running (by simpa using entry.pc)
  have step1 : Step (program base) a b := by
    rw [← h1]
    exact retireAt 1 entry.loaded entry.running aPC
  have step2 : Step (program base) b c := by
    rw [← h2]
    exact retireAt 2 entry.loaded entry.running bPC
  have step3 : Step (program base) c ((program base).evalInst instructions[3]! c) :=
    retireAt 3 entry.loaded entry.running cPC
  have observe0 : ObservedStep (program base) s a (eventAt base (s.readReg64 .x1) (s.readReg64 .x0) 0) := by
    rw [← h0]
    apply observeAt 0 entry.loaded entry.running (by simpa using entry.pc)
    · change s.mem.canRead (s.readReg64 .x1 + 0#64) 8 = true
      simpa only [BitVec.add_zero] using entry.proposedReadable
    · change (s.pc, some (s.readReg64 .x1 + 0#64, 8)) = _
      rw [entry.pc, BitVec.add_zero]
      simp [eventAt]
  have observe1 : ObservedStep (program base) a b (eventAt base (s.readReg64 .x1) (s.readReg64 .x0) 1) := by
    rw [← h1]
    apply observeAt 1 (s := a) entry.loaded entry.running aPC
    · change a.mem.canRead (a.readReg64 .x0 + 0#64) 8 = true
      simpa only [BitVec.add_zero] using (show a.mem.canRead (a.readReg64 .x0) 8 = true from entry.currentReadable)
    · change (a.pc, some (a.readReg64 .x0 + 0#64, 8)) = _
      rw [aPC, BitVec.add_zero]
      rfl
  have observe2 : ObservedStep (program base) b c (eventAt base (s.readReg64 .x1) (s.readReg64 .x0) 2) := by
    rw [← h2]
    apply observeAt 2 (s := b) entry.loaded entry.running bPC trivial
    change (b.pc, none) = _
    rw [bPC]
    rfl
  have observe3 : ObservedStep (program base) c ((program base).evalInst instructions[3]! c)
      (eventAt base (s.readReg64 .x1) (s.readReg64 .x0) 3) := by
    apply observeAt 3 (s := c) entry.loaded entry.running cPC trivial
    change (c.pc, none) = _
    rw [cPC]
    rfl
  by_cases early : proposed s < current s
  · let d := c.advancePC
    let e := (d.setMem (referenceMemory s)).advancePC
    have h4 : (program base).evalInst instructions[4]! d = e := by
      have step := Libp2p.ShellSize.ARM64.store base d x2 .x0 (by decide) entry.currentWritable
      have mem : referenceMemory s = s.mem.write64 (s.readReg64 .x0) (proposed s) := by
        simp [referenceMemory, deadline_eq, early]
      calc
        _ = (d.setMem (d.mem.write64 (d.readReg64 .x0) (d.readReg64 x2))).advancePC := step
        _ = e := by
          simp only [e, mem]
          rfl
    simp only [h3', if_pos early] at step3 observe3
    have dPC : d.pc = base + 16 := by
      change c.pc + 4 = _
      rw [cPC, BitVec.add_assoc]
      rfl
    have ePC : e.pc = base + 20 := by
      change d.pc + 4 = _
      rw [dPC, BitVec.add_assoc]
      rfl
    have written : HasImage base e.mem := by
      have preserved := preserve_code base s entry (proposed s)
      simpa [e, referenceMemory, deadline_eq, early, State.advancePC, State.setMem] using preserved
    have step4 : Step (program base) d e := by
      rw [← h4]
      exact retireAt 4 entry.loaded entry.running dPC
    let f := (e.writeReg64 .x0 0).advancePC
    have fPC : f.pc = base + 24 := by
      change e.pc + 4 = _
      rw [ePC, BitVec.add_assoc]
      rfl
    have step5 : Step (program base) e f := retireAt 5 written entry.running ePC
    have step6 := retireAt 6 (s := f) written entry.running fPC
    have observe4 : ObservedStep (program base) d e (eventAt base (s.readReg64 .x1) (s.readReg64 .x0) 4) := by
      rw [← h4]
      apply observeAt 4 (s := d) entry.loaded entry.running dPC
      · change d.mem.canWrite (d.readReg64 .x0 + 0#64) 8 = true
        simpa only [BitVec.add_zero] using (show d.mem.canWrite (d.readReg64 .x0) 8 = true from entry.currentWritable)
      · change (d.pc, some (d.readReg64 .x0 + 0#64, 8)) = _
        rw [dPC, BitVec.add_zero]
        rfl
    have observe5 : ObservedStep (program base) e f (eventAt base (s.readReg64 .x1) (s.readReg64 .x0) 5) := by
      apply observeAt 5 written entry.running ePC trivial
      change (e.pc, none) = _
      rw [ePC]
      rfl
    have observe6 := observeAt 6 (s := f) (input := s.readReg64 .x1) (output := s.readReg64 .x0)
      written entry.running fPC trivial (by change (f.pc, none) = _; rw [fPC]; rfl)
    simp only [finalState, callTrace, path, if_pos early, replay, h0, h1, h2, h3']
    have stepStore : (program base).evalInst instructions[4]! c.advancePC = e := h4
    rw [stepStore]
    refine ⟨?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
    · exact .step step0 <| .step step1 <| .step step2 <| .step step3 <|
        .step step4 <| .step step5 <| .step step6 <| .refl _
    · exact .next observe0 <| .next observe1 <| .next observe2 <| .next observe3 <|
        .next observe4 <| .next observe5 <| .next observe6 <| .done _
    · intro i keep
      have k0 : i ≠ 0#5 := by simp_all
      have k2 : i ≠ 2#5 := by simp_all
      have k3 : i ≠ 3#5 := by simp_all
      change ((program base).evalInst instructions[6]! f).readReg64 (.gpr i) = _
      rw [show (program base).evalInst instructions[6]! f = f.setPC (f.readReg64 .lr) from rfl]
      simp [f, e, d, c, b, a, x2, x3, Reg.x0, State.readReg64, State.writeReg64, State.setPC, State.advancePC, State.setMem, State.setPState,
        RegFile.read, RegFile.write, k0, k2, k3, Ne.symm k0, Ne.symm k2, Ne.symm k3]

  · simp only [h3', if_neg early] at step3 observe3
    let d := c.setPC (c.pc + 8)
    let f := (d.writeReg64 .x0 0).advancePC
    have dPC : d.pc = base + 20 := by
      change c.pc + 8 = _
      rw [cPC, BitVec.add_assoc]
      rfl
    have fPC : f.pc = base + 24 := by
      change d.pc + 4 = _
      rw [dPC, BitVec.add_assoc]
      rfl
    have step5 : Step (program base) d f := retireAt 5 entry.loaded entry.running dPC
    have step6 := retireAt 6 (s := f) entry.loaded entry.running fPC
    have observe5 : ObservedStep (program base) d f (eventAt base (s.readReg64 .x1) (s.readReg64 .x0) 5) := by
      apply observeAt 5 (s := d) entry.loaded entry.running dPC trivial
      change (d.pc, none) = _
      rw [dPC]
      rfl
    have observe6 := observeAt 6 (s := f) (input := s.readReg64 .x1) (output := s.readReg64 .x0)
      entry.loaded entry.running fPC trivial (by change (f.pc, none) = _; rw [fPC]; rfl)
    simp only [finalState, callTrace, path, if_neg early, replay, h0, h1, h2, h3', referenceMemory]
    refine ⟨?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
    · exact .step step0 <| .step step1 <| .step step2 <| .step step3 <|
        .step step5 <| .step step6 <| .refl _
    · exact .next observe0 <| .next observe1 <| .next observe2 <| .next observe3 <|
        .next observe5 <| .next observe6 <| .done _
    · intro i keep
      have k0 : i ≠ 0#5 := by simp_all
      have k2 : i ≠ 2#5 := by simp_all
      have k3 : i ≠ 3#5 := by simp_all
      change ((program base).evalInst instructions[6]! f).readReg64 (.gpr i) = _
      rw [show (program base).evalInst instructions[6]! f = f.setPC (f.readReg64 .lr) from rfl]
      simp [f, d, c, b, a, x2, x3, Reg.x0, State.readReg64, State.writeReg64, State.setPC, State.advancePC, State.setMem, State.setPState,
        RegFile.read, RegFile.write, k0, k2, k3, Ne.symm k0, Ne.symm k2, Ne.symm k3]


end Libp2p.WakeAt.ARM64
