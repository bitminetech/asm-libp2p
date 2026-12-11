import Requirements.DwRingARM64
import Proofs.ShellSizeARM64Steps

namespace Libp2p.DwRing.ARM64
open Arm64
open Libp2p.VarintLength.ARM64 (StepsN ambient write64_outside)
open Libp2p.ShellSize.ARM64 (load move madd store ret)
set_option linter.unusedSimpArgs false
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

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

private theorem preserve_code (base : BitVec 64) (s : State) (entry : Entry base s) (v : BitVec 64) :
    HasImage base (s.mem.write64 (s.readReg64 x2) v) := by
  apply write64_loaded _ entry.loaded
  intro i j k
  let pos : Fin 36 := ⟨4 * i.val + j.val, by omega⟩
  have apart := Ne.symm (entry.codeSeparate k pos)
  simpa [pos, BitVec.ofNat_add, BitVec.add_assoc] using apart

private theorem retireAt {base : BitVec 64} {s : State} (i : Fin 9)
    (loaded : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = base + BitVec.ofNat 64 (4 * i.val)) :
    Step (program base) s ((program base).evalInst instructions[i.val]! s) := by
  apply Step.exec running
  rw [pc]
  have bound : i.val < instructions.length := i.isLt
  simpa only [getElem!_pos instructions i.val bound] using fetch_instruction loaded i

private theorem observeAt {base input state output : BitVec 64} {s : State} (i : Fin 9)
    (loaded : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = base + BitVec.ofNat 64 (4 * i.val))
    (grant : accessGranted s instructions[i.val]!)
    (event : observe s instructions[i.val]! = eventAt base input state output i.val) :
    ObservedStep (program base) s ((program base).evalInst instructions[i.val]! s)
      (eventAt base input state output i.val) := by
  rw [← event]
  have bound : i.val < instructions.length := i.isLt
  rw [getElem!_pos instructions i.val bound] at grant ⊢
  apply ObservedStep.exec running _ (List.getElem_mem bound) grant
  rw [pc]
  exact fetch_instruction loaded i


theorem executes (base : Addr) (s : State) (entry : Entry base s) :
    ∃ final, StepsN (program base) 9 s final ∧ Retires (program base) (callTrace base s) s final ∧
      final.readReg64 .x0 = 0 ∧ final.pc = s.readReg64 .lr ∧ final.sp = s.sp ∧
      final.status = s.status ∧ final.trace = s.trace ∧ final.mem = referenceMemory s ∧
      ambient final = ambient s ∧
      (∀ i : BitVec 5, i ∉ [0#5, 1#5, 3#5, 4#5] → final.readReg64 (.gpr i) = s.readReg64 (.gpr i)) := by
  let a0 := s
  let a1 := (a0.writeReg64 x3 (ringSlots s)).advancePC
  let a2 := (a1.writeReg64 x4 (peerIndex s)).advancePC
  let a3 := (a2.writeReg64 .x1 (peerIndex s * ringSlots s)).advancePC
  let a4 := (a3.writeReg64 .x1 ((peerIndex s * ringSlots s) * 3)).advancePC
  let a5 := (a4.writeReg64 x3 (tableStart s)).advancePC
  let a6 := (a5.writeReg64 x3 (resultOffset s)).advancePC
  let a7 := (a6.setMem (referenceMemory s)).advancePC
  let a8 := (a7.writeReg64 .x0 0).advancePC
  let a9 := a8.setPC (s.readReg64 .lr)
  have h0 : (program base).evalInst instructions[0]! a0 = a1 := by
    exact load base a0 x3 1176 entry.countReadable
  have h1 : (program base).evalInst instructions[1]! a1 = a2 := by
    change (if !s.mem.canRead (s.readReg64 .x1 + 0) 8 then _ else _) = _
    simp [a2, peerIndex, entry.indexReadable, Memory.readSized, State.writeReg] <;> rfl
  have add_exact (a b : Addr) : (evalAddSub .W64 .ADD a b none).1 = a + b := by
    change (0#65 + (b.setWidth 65 + a.setWidth 65)).setWidth 64 = _
    rw [BitVec.zero_add, BitVec.setWidth_add _ _ (by decide)]
    simp [BitVec.setWidth_setWidth_of_le _ (by decide : 64 ≤ 65), BitVec.add_comm]
  have times_three (v : Addr) : v + (v <<< 1) = v * 3 := by
    rw [BitVec.shiftLeft_eq_mul_twoPow]
    calc
      _ = v * (1#64) + v * (2#64) := by rw [BitVec.mul_one]; rfl
      _ = v * (1 + 2) := BitVec.mul_add.symm
      _ = v * 3 := rfl
  have h2 : (program base).evalInst instructions[2]! a2 = a3 := by
    change (a2.writeReg64 .x1 (0#64 + peerIndex s * ringSlots s)).advancePC = _
    rw [BitVec.zero_add]
  have h3 : (program base).evalInst instructions[3]! a3 = a4 := by
    change (a3.writeReg64 .x1 (evalAddSub .W64 .ADD
      (peerIndex s * ringSlots s) ((peerIndex s * ringSlots s) <<< 1) none).1).advancePC = _
    rw [add_exact, times_three]
  have h4 : (program base).evalInst instructions[4]! a4 = a5 := by
    exact load base a4 x3 1480 entry.tableReadable
  have h5 : (program base).evalInst instructions[5]! a5 = a6 := by
    change (a5.writeReg64 x3 (evalAddSub .W64 .ADD (tableStart s)
      (((peerIndex s * ringSlots s) * 3) <<< 4) none).1).advancePC = _
    rw [add_exact, BitVec.shiftLeft_eq_mul_twoPow, BitVec.mul_assoc]
    change (a5.writeReg64 x3 (tableStart s + (peerIndex s * ringSlots s) *
      BitVec.ofNat 64 recordSize)).advancePC = _
    rw [scalarOffset]
    rfl
  have h6 : (program base).evalInst instructions[6]! a6 = a7 := by
    exact store base a6 x3 x2 (by decide) entry.outputWritable
  have h7 : (program base).evalInst instructions[7]! a7 = a8 := rfl
  have h8 : (program base).evalInst instructions[8]! a8 = a9 := rfl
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
  have step0 : Step (program base) a0 a1 := by
    rw [← h0]
    exact retireAt 0 entry.loaded entry.running pc0
  have obs0 : ObservedStep (program base) a0 a1
      (eventAt base (s.readReg64 .x1) (s.readReg64 .x0) (s.readReg64 x2) 0) := by
    rw [← h0]
    refine observeAt 0 entry.loaded entry.running pc0 ?_ ?_
    · change s.mem.canRead (ringSlotsAddress s) 8 = true
      exact entry.countReadable
    · change (a0.pc, some ((ringSlotsAddress s), 8)) = _
      rw [pc0]
      simp [eventAt, BitVec.add_zero, ringSlotsAddress, tableField] <;> rfl
  have step1 : Step (program base) a1 a2 := by
    rw [← h1]
    exact retireAt 1 entry.loaded entry.running pc1
  have obs1 : ObservedStep (program base) a1 a2
      (eventAt base (s.readReg64 .x1) (s.readReg64 .x0) (s.readReg64 x2) 1) := by
    rw [← h1]
    refine observeAt 1 entry.loaded entry.running pc1 ?_ ?_
    · change s.mem.canRead (s.readReg64 .x1 + 0) 8 = true
      exact by simpa using entry.indexReadable
    · change (a1.pc, some ((s.readReg64 .x1 + 0), 8)) = _
      rw [pc1]
      simp [eventAt, BitVec.add_zero, ringSlotsAddress, tableField] <;> rfl
  have step2 : Step (program base) a2 a3 := by
    rw [← h2]
    exact retireAt 2 entry.loaded entry.running pc2
  have obs2 : ObservedStep (program base) a2 a3
      (eventAt base (s.readReg64 .x1) (s.readReg64 .x0) (s.readReg64 x2) 2) := by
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
      (eventAt base (s.readReg64 .x1) (s.readReg64 .x0) (s.readReg64 x2) 3) := by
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
      (eventAt base (s.readReg64 .x1) (s.readReg64 .x0) (s.readReg64 x2) 4) := by
    rw [← h4]
    refine observeAt 4 entry.loaded entry.running pc4 ?_ ?_
    · change s.mem.canRead (tableField s) 8 = true
      exact entry.tableReadable
    · change (a4.pc, some ((tableField s), 8)) = _
      rw [pc4]
      simp [eventAt, BitVec.add_zero, ringSlotsAddress, tableField] <;> rfl
  have step5 : Step (program base) a5 a6 := by
    rw [← h5]
    exact retireAt 5 entry.loaded entry.running pc5
  have obs5 : ObservedStep (program base) a5 a6
      (eventAt base (s.readReg64 .x1) (s.readReg64 .x0) (s.readReg64 x2) 5) := by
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
      (eventAt base (s.readReg64 .x1) (s.readReg64 .x0) (s.readReg64 x2) 6) := by
    rw [← h6]
    refine observeAt 6 entry.loaded entry.running pc6 ?_ ?_
    · change s.mem.canWrite (s.readReg64 x2 + 0) 8 = true
      exact by simpa using entry.outputWritable
    · change (a6.pc, some ((s.readReg64 x2 + 0), 8)) = _
      rw [pc6]
      simp [eventAt, BitVec.add_zero, ringSlotsAddress, tableField] <;> rfl
  have step7 : Step (program base) a7 a8 := by
    rw [← h7]
    exact retireAt 7 written entry.running pc7
  have obs7 : ObservedStep (program base) a7 a8
      (eventAt base (s.readReg64 .x1) (s.readReg64 .x0) (s.readReg64 x2) 7) := by
    rw [← h7]
    refine observeAt 7 written entry.running pc7 ?_ ?_
    · trivial
    · change (a7.pc, none) = _
      rw [pc7]
      rfl
  have step8 : Step (program base) a8 a9 := by
    rw [← h8]
    exact retireAt 8 written entry.running pc8
  have obs8 : ObservedStep (program base) a8 a9
      (eventAt base (s.readReg64 .x1) (s.readReg64 .x0) (s.readReg64 x2) 8) := by
    rw [← h8]
    refine observeAt 8 written entry.running pc8 ?_ ?_
    · trivial
    · change (a8.pc, none) = _
      rw [pc8]
      rfl
  refine ⟨a9, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  · exact .step step0 <| .step step1 <| .step step2 <| .step step3 <| .step step4 <| .step step5 <| .step step6 <| .step step7 <| .step step8 <| .refl _
  · exact .next obs0 <| .next obs1 <| .next obs2 <| .next obs3 <| .next obs4 <| .next obs5 <| .next obs6 <| .next obs7 <| .next obs8 <| .done _
  · intro i keep
    have k0 : i ≠ 0#5 := by simp_all
    have k1 : i ≠ 1#5 := by simp_all
    have k3 : i ≠ 3#5 := by simp_all
    have k4 : i ≠ 4#5 := by simp_all
    simp [a9, a8, a7, a6, a5, a4, a3, a2, a1, a0, x3, x4, Reg.x0, Reg.x1,
      State.readReg64, State.writeReg64, State.setPC, State.advancePC, State.setMem,
      RegFile.read, RegFile.write, k0, k1, k3, k4, Ne.symm k0, Ne.symm k1, Ne.symm k3, Ne.symm k4]

end Libp2p.DwRing.ARM64
