import Requirements.ParamsARM64
import Proofs.ShellSizeARM64Steps

namespace Libp2p.Params.ARM64
open Arm64
open Libp2p.VarintLength.ARM64 (StepsN ambient write64_outside compareFlags)
open Libp2p.ShellSize.ARM64 (load move madd store ret compare_zero)
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2600000

private theorem ands_registers (base : Addr) (s : State) :
    ((program base).evalInst instructions[10]! s).regs = s.regs := rfl

private theorem write64_loaded {base p : BitVec 64} {m : Memory} (v : BitVec 64)
    (loaded : HasImage base m)
    (disjoint : ∀ (i : Fin 18) (j : Fin 4) (k : Fin 8),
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
    HasImage base (s.mem.write64 (s.readReg64 x2) v) := by
  apply write64_loaded _ entry.loaded
  intro i j k
  let pos : Fin 72 := ⟨4 * i.val + j.val, by omega⟩
  have apart := Ne.symm (entry.codeSeparate k pos)
  simpa [pos, BitVec.ofNat_add, BitVec.add_assoc] using apart

private theorem retireAt {base : BitVec 64} {s : State} (i : Fin 18)
    (loaded : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = base + BitVec.ofNat 64 (4 * i.val)) :
    Step (program base) s ((program base).evalInst instructions[i.val]! s) := by
  apply Step.exec running
  rw [pc]
  have bound : i.val < instructions.length := i.isLt
  simpa only [getElem!_pos instructions i.val bound] using fetch_instruction loaded i

private theorem observeAt {base input table usedAddr flagsAddr scoringAddr output : BitVec 64} {s : State} (i : Fin 18)
    (loaded : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = base + BitVec.ofNat 64 (4 * i.val))
    (grant : accessGranted s instructions[i.val]!)
    (event : observe s instructions[i.val]! = eventAt base input table usedAddr flagsAddr scoringAddr output i.val) :
    ObservedStep (program base) s ((program base).evalInst instructions[i.val]! s)
      (eventAt base input table usedAddr flagsAddr scoringAddr output i.val) := by
  rw [← event]
  have bound : i.val < instructions.length := i.isLt
  rw [getElem!_pos instructions i.val bound] at grant ⊢
  apply ObservedStep.exec running _ (List.getElem_mem bound) grant
  rw [pc]
  exact fetch_instruction loaded i


theorem executes (base : Addr) (s : State) (entry : Entry base s) :
    ∃ final, StepsN (program base) 18 s final ∧ Retires (program base) (callTrace base s) s final ∧
      final.readReg64 .x0 = 0 ∧ final.pc = s.readReg64 .lr ∧ final.sp = s.sp ∧
      final.status = s.status ∧ final.trace = s.trace ∧ final.mem = referenceMemory s ∧
      ambient final = ambient s ∧
      (∀ i : BitVec 5, i ∉ [0#5, 1#5, 3#5, 4#5] → final.readReg64 (.gpr i) = s.readReg64 (.gpr i)) := by
  let a0 := s
  let a1 := (a0.writeReg64 .x1 (indexValue s)).advancePC
  let a2 := (a1.writeReg64 x3 (tableStart s)).advancePC
  let a3 := (a2.writeReg64 x4 456).advancePC
  let a4 := (a3.writeReg64 .x1 (tableStart s + indexValue s * 456)).advancePC
  let a5 := (a4.writeReg64 x3 (usedAddress s)).advancePC
  let a6 := (a5.writeReg64 .x1 (tableStart s + indexValue s * 456 + 320)).advancePC
  let a7 := (a6.writeReg64 x4 (used s)).advancePC
  let a8 := (a7.setPState (compareFlags (used s) 0)).advancePC
  let a9 := (a8.writeReg64 .x1 (if used s = 0#64 then 0 else a8.readReg64 .x1)).advancePC
  let a10 := (a9.writeReg64 x4 (flags s)).advancePC
  let a11 := (program base).evalInst instructions[10]! a10
  let a12 := (a11.writeReg64 .x1 (if flags s &&& 2#64 = 0#64 then 0 else a11.readReg64 .x1)).advancePC
  let a13 := (a12.writeReg64 x4 (scoring s)).advancePC
  let a14 := (a13.setPState (compareFlags (scoring s) 0)).advancePC
  let a15 := (a14.writeReg64 .x1 (resultOffset s)).advancePC
  let a16 := (a15.setMem (referenceMemory s)).advancePC
  let a17 := (a16.writeReg64 .x0 0).advancePC
  let a18 := a17.setPC (s.readReg64 .lr)
  have h0 : (program base).evalInst instructions[0]! a0 = a1 := by
    change (if !s.mem.canRead (s.readReg64 .x1 + 0) 8 then _ else _) = _
    simp [a1, a0, indexValue, entry.indexReadable, Memory.readSized, State.writeReg]
  have h1 : (program base).evalInst instructions[1]! a1 = a2 := by
    exact load base a1 x3 1344 entry.tableReadable
  have h2 : (program base).evalInst instructions[2]! a2 = a3 := by
    rfl
  have h3 : (program base).evalInst instructions[3]! a3 = a4 := by
    rfl
  have h4 : (program base).evalInst instructions[4]! a4 = a5 := by
    change (a4.writeReg64 x3 (evalAddSub .W64 .ADD (s.readReg64 .x0)
      ((tableStart s + indexValue s * 456) <<< 0) none).1).advancePC = _
    have add_exact (a b : Addr) : (evalAddSub .W64 .ADD a b none).1 = a + b := by
      change (0#65 + (b.setWidth 65 + a.setWidth 65)).setWidth 64 = _
      rw [BitVec.zero_add, BitVec.setWidth_add _ _ (by decide)]
      simp [BitVec.setWidth_setWidth_of_le _ (by decide : 64 ≤ 65), BitVec.add_comm]
    simp only [BitVec.shiftLeft_zero, add_exact]
    rfl
  have h5 : (program base).evalInst instructions[5]! a5 = a6 := by
    exact ShellSize.ARM64.add_imm base a5 .x1 .x1 320
  have h6 : (program base).evalInst instructions[6]! a6 = a7 := by
    change (if !s.mem.canRead (usedAddress s + 0#64) 8 then _ else _) = _
    rw [BitVec.add_zero, entry.usedReadable]
    simp [a7, used, Memory.readSized, State.writeReg, show a6.readReg64 x3 = usedAddress s by rfl,
      show a6.mem = s.mem by rfl]
  have h7 : (program base).evalInst instructions[7]! a7 = a8 := by
    rfl
  have h8 : (program base).evalInst instructions[8]! a8 = a9 := by
    change (a8.writeReg64 .x1 (if (compareFlags (used s) 0).z then 0 else a8.readReg64 .x1)).advancePC = _
    simp only [compare_zero, beq_iff_eq]
    rfl
  have h9 : (program base).evalInst instructions[9]! a9 = a10 := by
    change (if !s.mem.canRead (flagsAddress s) 8 then _ else _) = _
    simp only [entry.flagsReadable, Bool.not_true, Bool.false_eq_true, if_false]
    rfl
  have h10 : (program base).evalInst instructions[10]! a10 = a11 := by
    rfl
  have h11 : (program base).evalInst instructions[11]! a11 = a12 := by
    change (a11.writeReg64 .x1 (if (flags s &&& 2#64 == 0#64) then 0 else a11.readReg64 .x1)).advancePC = _
    simp only [beq_iff_eq]
    rfl
  have h12 : (program base).evalInst instructions[12]! a12 = a13 := by
    exact load base a12 x4 920 entry.scoringReadable
  have h13 : (program base).evalInst instructions[13]! a13 = a14 := by
    rfl
  have h14 : (program base).evalInst instructions[14]! a14 = a15 := by
    change (a14.writeReg64 .x1 (if (compareFlags (scoring s) 0).z then 0 else a14.readReg64 .x1)).advancePC = _
    simp only [compare_zero, beq_iff_eq]
    change _ = (a14.writeReg64 .x1 (resultOffset s)).advancePC
    have value : (if scoring s = 0#64 then 0 else if flags s &&& 2#64 = 0#64 then 0 else
        if used s = 0#64 then 0 else tableStart s + indexValue s * 456 + 320) = resultOffset s :=
      guardSelect _ _ _ _ _
    exact congrArg (fun val => (a14.writeReg64 .x1 val).advancePC) value
  have h15 : (program base).evalInst instructions[15]! a15 = a16 := by
    exact store base a15 .x1 x2 (by decide) entry.outputWritable
  have h16 : (program base).evalInst instructions[16]! a16 = a17 := by
    rfl
  have h17 : (program base).evalInst instructions[17]! a17 = a18 := by
    rfl
  have written : HasImage base (referenceMemory s) := preserve_code base s entry (resultOffset s)
  have pc0 : a0.pc = base + BitVec.ofNat 64 (4 * 0) := by simpa using entry.pc
  have pc1 : a1.pc = base + BitVec.ofNat 64 (4 * 1) := by change a0.pc + 4 = _; rw [pc0, BitVec.add_assoc]; rfl
  have pc2 : a2.pc = base + BitVec.ofNat 64 (4 * 2) := by change a1.pc + 4 = _; rw [pc1, BitVec.add_assoc]; rfl
  have pc3 : a3.pc = base + BitVec.ofNat 64 (4 * 3) := by change a2.pc + 4 = _; rw [pc2, BitVec.add_assoc]; rfl
  have pc4 : a4.pc = base + BitVec.ofNat 64 (4 * 4) := by change a3.pc + 4 = _; rw [pc3, BitVec.add_assoc]; rfl
  have pc5 : a5.pc = base + BitVec.ofNat 64 (4 * 5) := by change a4.pc + 4 = _; rw [pc4, BitVec.add_assoc]; rfl
  have pc6 : a6.pc = base + BitVec.ofNat 64 (4 * 6) := by change a5.pc + 4 = _; rw [pc5, BitVec.add_assoc]; rfl
  have pc7 : a7.pc = base + BitVec.ofNat 64 (4 * 7) := by change a6.pc + 4 = _; rw [pc6, BitVec.add_assoc]; rfl
  have pc8 : a8.pc = base + BitVec.ofNat 64 (4 * 8) := by change a7.pc + 4 = _; rw [pc7, BitVec.add_assoc]; rfl
  have pc9 : a9.pc = base + BitVec.ofNat 64 (4 * 9) := by change a8.pc + 4 = _; rw [pc8, BitVec.add_assoc]; rfl
  have pc10 : a10.pc = base + BitVec.ofNat 64 (4 * 10) := by change a9.pc + 4 = _; rw [pc9, BitVec.add_assoc]; rfl
  have pc11 : a11.pc = base + BitVec.ofNat 64 (4 * 11) := by change a10.pc + 4 = _; rw [pc10, BitVec.add_assoc]; rfl
  have pc12 : a12.pc = base + BitVec.ofNat 64 (4 * 12) := by change a11.pc + 4 = _; rw [pc11, BitVec.add_assoc]; rfl
  have pc13 : a13.pc = base + BitVec.ofNat 64 (4 * 13) := by change a12.pc + 4 = _; rw [pc12, BitVec.add_assoc]; rfl
  have pc14 : a14.pc = base + BitVec.ofNat 64 (4 * 14) := by change a13.pc + 4 = _; rw [pc13, BitVec.add_assoc]; rfl
  have pc15 : a15.pc = base + BitVec.ofNat 64 (4 * 15) := by change a14.pc + 4 = _; rw [pc14, BitVec.add_assoc]; rfl
  have pc16 : a16.pc = base + BitVec.ofNat 64 (4 * 16) := by change a15.pc + 4 = _; rw [pc15, BitVec.add_assoc]; rfl
  have pc17 : a17.pc = base + BitVec.ofNat 64 (4 * 17) := by change a16.pc + 4 = _; rw [pc16, BitVec.add_assoc]; rfl
  have step0 : Step (program base) a0 a1 := by
    rw [← h0]
    exact retireAt 0 entry.loaded entry.running pc0
  have obs0 : ObservedStep (program base) a0 a1
      (eventAt base (s.readReg64 .x1) (tableField s) (usedAddress s)
        (flagsAddress s) (scoringAddress s) (s.readReg64 x2) 0) := by
    rw [← h0]
    refine observeAt 0 entry.loaded entry.running pc0 ?_ ?_
    · change s.mem.canRead (s.readReg64 .x1 + 0#64) 8 = true
      simpa only [BitVec.add_zero] using entry.indexReadable
    · change (a0.pc, some (s.readReg64 .x1 + 0#64, 8)) = _
      rw [pc0]
      try simp only [BitVec.add_zero]
      rfl
  have step1 : Step (program base) a1 a2 := by
    rw [← h1]
    exact retireAt 1 entry.loaded entry.running pc1
  have obs1 : ObservedStep (program base) a1 a2
      (eventAt base (s.readReg64 .x1) (tableField s) (usedAddress s)
        (flagsAddress s) (scoringAddress s) (s.readReg64 x2) 1) := by
    rw [← h1]
    refine observeAt 1 entry.loaded entry.running pc1 ?_ ?_
    · change s.mem.canRead (tableField s) 8 = true
      simpa only [BitVec.add_zero] using entry.tableReadable
    · change (a1.pc, some (tableField s, 8)) = _
      rw [pc1]
      try simp only [BitVec.add_zero]
      rfl
  have step2 : Step (program base) a2 a3 := by
    rw [← h2]
    exact retireAt 2 entry.loaded entry.running pc2
  have obs2 : ObservedStep (program base) a2 a3
      (eventAt base (s.readReg64 .x1) (tableField s) (usedAddress s)
        (flagsAddress s) (scoringAddress s) (s.readReg64 x2) 2) := by
    rw [← h2]
    refine observeAt 2 entry.loaded entry.running pc2 ?_ ?_
    · trivial
    · change (a2.pc, none) = _
      rw [pc2]
      rfl
  have step3 : Step (program base) a3 a4 := by
    rw [← h3]
    exact retireAt 3 entry.loaded entry.running pc3
  have obs3 : ObservedStep (program base) a3 a4
      (eventAt base (s.readReg64 .x1) (tableField s) (usedAddress s)
        (flagsAddress s) (scoringAddress s) (s.readReg64 x2) 3) := by
    rw [← h3]
    refine observeAt 3 entry.loaded entry.running pc3 ?_ ?_
    · trivial
    · change (a3.pc, none) = _
      rw [pc3]
      rfl
  have step4 : Step (program base) a4 a5 := by
    rw [← h4]
    exact retireAt 4 entry.loaded entry.running pc4
  have obs4 : ObservedStep (program base) a4 a5
      (eventAt base (s.readReg64 .x1) (tableField s) (usedAddress s)
        (flagsAddress s) (scoringAddress s) (s.readReg64 x2) 4) := by
    rw [← h4]
    refine observeAt 4 entry.loaded entry.running pc4 ?_ ?_
    · trivial
    · change (a4.pc, none) = _
      rw [pc4]
      rfl
  have step5 : Step (program base) a5 a6 := by
    rw [← h5]
    exact retireAt 5 entry.loaded entry.running pc5
  have obs5 : ObservedStep (program base) a5 a6
      (eventAt base (s.readReg64 .x1) (tableField s) (usedAddress s)
        (flagsAddress s) (scoringAddress s) (s.readReg64 x2) 5) := by
    rw [← h5]
    refine observeAt 5 entry.loaded entry.running pc5 ?_ ?_
    · trivial
    · change (a5.pc, none) = _
      rw [pc5]
      rfl
  have step6 : Step (program base) a6 a7 := by
    rw [← h6]
    exact retireAt 6 entry.loaded entry.running pc6
  have obs6 : ObservedStep (program base) a6 a7
      (eventAt base (s.readReg64 .x1) (tableField s) (usedAddress s)
        (flagsAddress s) (scoringAddress s) (s.readReg64 x2) 6) := by
    rw [← h6]
    refine observeAt 6 entry.loaded entry.running pc6 ?_ ?_
    · change s.mem.canRead (usedAddress s + 0#64) 8 = true
      simpa only [BitVec.add_zero] using entry.usedReadable
    · change (a6.pc, some (usedAddress s + 0#64, 8)) = _
      rw [pc6]
      try simp only [BitVec.add_zero]
      rfl
  have step7 : Step (program base) a7 a8 := by
    rw [← h7]
    exact retireAt 7 entry.loaded entry.running pc7
  have obs7 : ObservedStep (program base) a7 a8
      (eventAt base (s.readReg64 .x1) (tableField s) (usedAddress s)
        (flagsAddress s) (scoringAddress s) (s.readReg64 x2) 7) := by
    rw [← h7]
    refine observeAt 7 entry.loaded entry.running pc7 ?_ ?_
    · trivial
    · change (a7.pc, none) = _
      rw [pc7]
      rfl
  have step8 : Step (program base) a8 a9 := by
    rw [← h8]
    exact retireAt 8 entry.loaded entry.running pc8
  have obs8 : ObservedStep (program base) a8 a9
      (eventAt base (s.readReg64 .x1) (tableField s) (usedAddress s)
        (flagsAddress s) (scoringAddress s) (s.readReg64 x2) 8) := by
    rw [← h8]
    refine observeAt 8 entry.loaded entry.running pc8 ?_ ?_
    · trivial
    · change (a8.pc, none) = _
      rw [pc8]
      rfl
  have step9 : Step (program base) a9 a10 := by
    rw [← h9]
    exact retireAt 9 entry.loaded entry.running pc9
  have obs9 : ObservedStep (program base) a9 a10
      (eventAt base (s.readReg64 .x1) (tableField s) (usedAddress s)
        (flagsAddress s) (scoringAddress s) (s.readReg64 x2) 9) := by
    rw [← h9]
    refine observeAt 9 entry.loaded entry.running pc9 ?_ ?_
    · change s.mem.canRead (flagsAddress s) 8 = true
      simpa only [BitVec.add_zero] using entry.flagsReadable
    · change (a9.pc, some (flagsAddress s, 8)) = _
      rw [pc9]
      try simp only [BitVec.add_zero]
      rfl
  have step10 : Step (program base) a10 a11 := by
    rw [← h10]
    exact retireAt 10 entry.loaded entry.running pc10
  have obs10 : ObservedStep (program base) a10 a11
      (eventAt base (s.readReg64 .x1) (tableField s) (usedAddress s)
        (flagsAddress s) (scoringAddress s) (s.readReg64 x2) 10) := by
    rw [← h10]
    refine observeAt 10 entry.loaded entry.running pc10 ?_ ?_
    · trivial
    · change (a10.pc, none) = _
      rw [pc10]
      rfl
  have step11 : Step (program base) a11 a12 := by
    rw [← h11]
    exact retireAt 11 entry.loaded entry.running pc11
  have obs11 : ObservedStep (program base) a11 a12
      (eventAt base (s.readReg64 .x1) (tableField s) (usedAddress s)
        (flagsAddress s) (scoringAddress s) (s.readReg64 x2) 11) := by
    rw [← h11]
    refine observeAt 11 entry.loaded entry.running pc11 ?_ ?_
    · trivial
    · change (a11.pc, none) = _
      rw [pc11]
      rfl
  have step12 : Step (program base) a12 a13 := by
    rw [← h12]
    exact retireAt 12 entry.loaded entry.running pc12
  have obs12 : ObservedStep (program base) a12 a13
      (eventAt base (s.readReg64 .x1) (tableField s) (usedAddress s)
        (flagsAddress s) (scoringAddress s) (s.readReg64 x2) 12) := by
    rw [← h12]
    refine observeAt 12 entry.loaded entry.running pc12 ?_ ?_
    · change s.mem.canRead (scoringAddress s) 8 = true
      simpa only [BitVec.add_zero] using entry.scoringReadable
    · change (a12.pc, some (scoringAddress s, 8)) = _
      rw [pc12]
      try simp only [BitVec.add_zero]
      rfl
  have step13 : Step (program base) a13 a14 := by
    rw [← h13]
    exact retireAt 13 entry.loaded entry.running pc13
  have obs13 : ObservedStep (program base) a13 a14
      (eventAt base (s.readReg64 .x1) (tableField s) (usedAddress s)
        (flagsAddress s) (scoringAddress s) (s.readReg64 x2) 13) := by
    rw [← h13]
    refine observeAt 13 entry.loaded entry.running pc13 ?_ ?_
    · trivial
    · change (a13.pc, none) = _
      rw [pc13]
      rfl
  have step14 : Step (program base) a14 a15 := by
    rw [← h14]
    exact retireAt 14 entry.loaded entry.running pc14
  have obs14 : ObservedStep (program base) a14 a15
      (eventAt base (s.readReg64 .x1) (tableField s) (usedAddress s)
        (flagsAddress s) (scoringAddress s) (s.readReg64 x2) 14) := by
    rw [← h14]
    refine observeAt 14 entry.loaded entry.running pc14 ?_ ?_
    · trivial
    · change (a14.pc, none) = _
      rw [pc14]
      rfl
  have step15 : Step (program base) a15 a16 := by
    rw [← h15]
    exact retireAt 15 entry.loaded entry.running pc15
  have obs15 : ObservedStep (program base) a15 a16
      (eventAt base (s.readReg64 .x1) (tableField s) (usedAddress s)
        (flagsAddress s) (scoringAddress s) (s.readReg64 x2) 15) := by
    rw [← h15]
    refine observeAt 15 entry.loaded entry.running pc15 ?_ ?_
    · change s.mem.canWrite (s.readReg64 x2 + 0#64) 8 = true
      simpa only [BitVec.add_zero] using entry.outputWritable
    · change (a15.pc, some (s.readReg64 x2 + 0#64, 8)) = _
      rw [pc15]
      try simp only [BitVec.add_zero]
      rfl
  have step16 : Step (program base) a16 a17 := by
    rw [← h16]
    exact retireAt 16 written entry.running pc16
  have obs16 : ObservedStep (program base) a16 a17
      (eventAt base (s.readReg64 .x1) (tableField s) (usedAddress s)
        (flagsAddress s) (scoringAddress s) (s.readReg64 x2) 16) := by
    rw [← h16]
    refine observeAt 16 written entry.running pc16 ?_ ?_
    · trivial
    · change (a16.pc, none) = _
      rw [pc16]
      rfl
  have step17 : Step (program base) a17 a18 := by
    rw [← h17]
    exact retireAt 17 written entry.running pc17
  have obs17 : ObservedStep (program base) a17 a18
      (eventAt base (s.readReg64 .x1) (tableField s) (usedAddress s)
        (flagsAddress s) (scoringAddress s) (s.readReg64 x2) 17) := by
    rw [← h17]
    refine observeAt 17 written entry.running pc17 ?_ ?_
    · trivial
    · change (a17.pc, none) = _
      rw [pc17]
      rfl
  refine ⟨a18, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  · exact .step step0 <| .step step1 <| .step step2 <| .step step3 <| .step step4 <| .step step5 <| .step step6 <| .step step7 <| .step step8 <| .step step9 <| .step step10 <| .step step11 <| .step step12 <| .step step13 <| .step step14 <| .step step15 <| .step step16 <| .step step17 <| .refl _
  · exact .next obs0 <| .next obs1 <| .next obs2 <| .next obs3 <| .next obs4 <| .next obs5 <| .next obs6 <| .next obs7 <| .next obs8 <| .next obs9 <| .next obs10 <| .next obs11 <| .next obs12 <| .next obs13 <| .next obs14 <| .next obs15 <| .next obs16 <| .next obs17 <| .done _
  · intro i keep
    have k0 : i ≠ 0#5 := by simp_all
    have k1 : i ≠ 1#5 := by simp_all
    have k3 : i ≠ 3#5 := by simp_all
    have k4 : i ≠ 4#5 := by simp_all
    have andsRegs : a11.regs = a10.regs := ands_registers base a10
    simp [a18, a17, a16, a15, a14, a13, a12, x3, x4, Reg.x0, Reg.x1,
      State.readReg64, State.writeReg64, State.setPC, State.advancePC, State.setMem,
      State.setPState, RegFile.read, RegFile.write, k0, k1, k3, k4, Ne.symm k0, Ne.symm k1,
      Ne.symm k3, Ne.symm k4, andsRegs,
      a10, a9, a8, a7, a6, a5, a4, a3, a2, a1, a0]

end Libp2p.Params.ARM64
