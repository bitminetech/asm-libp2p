import Requirements.StreamIndexARM64
import Proofs.ShellSizeARM64Steps
import Proofs.StreamIndexReference

namespace Libp2p.StreamIndex.ARM64
open Arm64
open Libp2p.VarintLength.ARM64 (StepsN ambient write64_outside)
open Libp2p.ShellSize.ARM64 (load store)
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2600000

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

private theorem preserve_code (base : BitVec 64) (s : State) (entry : Entry base s) (v : BitVec 64) :
    HasImage base (s.mem.write64 (s.readReg64 x2) v) := by
  apply write64_loaded _ entry.loaded
  intro i j k
  let pos : Fin 44 := ⟨4 * i.val + j.val, by omega⟩
  have apart := Ne.symm (entry.codeSeparate k pos)
  simpa [pos, BitVec.ofNat_add, BitVec.add_assoc] using apart

private theorem retireAt {base : BitVec 64} {s : State} (i : Fin 11)
    (loaded : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = base + BitVec.ofNat 64 (4 * i.val)) :
    Step (program base) s ((program base).evalInst instructions[i.val]! s) := by
  apply Step.exec running
  rw [pc]
  have bound : i.val < instructions.length := i.isLt
  simpa only [getElem!_pos instructions i.val bound] using fetch_instruction loaded i

private theorem observeAt {base input table output : BitVec 64} {s : State} (i : Fin 11)
    (loaded : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = base + BitVec.ofNat 64 (4 * i.val))
    (grant : accessGranted s instructions[i.val]!)
    (event : observe s instructions[i.val]! = eventAt base input table output i.val) :
    ObservedStep (program base) s ((program base).evalInst instructions[i.val]! s)
      (eventAt base input table output i.val) := by
  rw [← event]
  have bound : i.val < instructions.length := i.isLt
  rw [getElem!_pos instructions i.val bound] at grant ⊢
  apply ObservedStep.exec running _ (List.getElem_mem bound) grant
  rw [pc]
  exact fetch_instruction loaded i


private theorem sub_value (a b : Addr) : (AddWithCarry64 a (~~~b) true).1 = a - b := by
  change (1#65 + ((~~~b).setWidth 65 + a.setWidth 65)).setWidth 64 = _
  rw [BitVec.setWidth_add _ _ (by decide), BitVec.setWidth_add _ _ (by decide)]
  simp only [BitVec.setWidth_setWidth_of_le _ (by decide : 64 ≤ 65), BitVec.setWidth_eq]
  change 1#64 + (~~~b + a) = _
  rw [← BitVec.add_assoc, BitVec.add_comm (1#64) (~~~b), ← BitVec.neg_eq_not_add,
    BitVec.add_comm, ← BitVec.sub_eq_add_neg]

private theorem extract_value (input : Addr) :
    (input >>> 5) &&& 0xffffffff#64 = (input.extractLsb' 5 32).setWidth 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [show 0xffffffff#64 = (BitVec.allOnes 32).setWidth 64 from rfl]
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_allOnes, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
  by_cases small : i < 32 <;> simp [small]

theorem executes (base : Addr) (s : State) (entry : Entry base s) :
    ∃ final, StepsN (program base) 11 s final ∧ Retires (program base) (callTrace base s) s final ∧
      final.readReg64 .x0 = 0 ∧ final.pc = s.readReg64 .lr ∧ final.sp = s.sp ∧
      final.status = s.status ∧ final.trace = s.trace ∧ final.mem = referenceMemory s ∧
      ambient final = ambient s ∧
      (∀ i : BitVec 5, i ∉ [0#5, 1#5, 3#5] → final.readReg64 (.gpr i) = s.readReg64 (.gpr i)) := by
  let a0 := s
  let a1 := (a0.writeReg64 .x1 (inputOffset s)).advancePC
  let a2 := (a1.writeReg64 .x0 (tableStart s)).advancePC
  let a3 := (a2.writeReg64 .x0 (inputOffset s - tableStart s)).advancePC
  let a4 := (a3.writeReg64 x3 0x6f4e).advancePC
  let a5 := (a4.writeReg64 x3 0xd37a6f4e).advancePC
  let a6 := (a5.writeReg64 x3 0x1d37a6f4e).advancePC
  let product := (inputOffset s - tableStart s) * 0x1d37a6f4e#64
  let a7 := (a6.writeReg64 .x0 product).advancePC
  let a8 := (a7.writeReg64 .x0 (resultIndex s)).advancePC
  let a9 := (a8.setMem (referenceMemory s)).advancePC
  let a10 := (a9.writeReg64 .x0 0).advancePC
  let a11 := a10.setPC (s.readReg64 .lr)
  have h0 : (program base).evalInst instructions[0]! a0 = a1 := by
    change (if !s.mem.canRead (s.readReg64 .x1 + 0) 8 then _ else _) = _
    simp [a1, a0, inputOffset, entry.indexReadable, Memory.readSized, State.writeReg]
  have h1 : (program base).evalInst instructions[1]! a1 = a2 :=
    load base a1 .x0 1312 entry.tableReadable
  have h2 : (program base).evalInst instructions[2]! a2 = a3 := by
    change (a2.writeReg64 .x0 (AddWithCarry64 (inputOffset s) (~~~(tableStart s <<< (0 : Nat))) true).1).advancePC = _
    rw [BitVec.shiftLeft_zero, sub_value]
  have h3 : (program base).evalInst instructions[3]! a3 = a4 := rfl
  have h4 : (program base).evalInst instructions[4]! a4 = a5 := by
    change (a4.writeReg64 x3 ((28494#64 &&& ~~~(65535#64 <<< 16)) ||| (54138#64 <<< 16))).advancePC = _
    rfl
  have h5 : (program base).evalInst instructions[5]! a5 = a6 := by
    change (a5.writeReg64 x3 ((3548016462#64 &&& ~~~(65535#64 <<< 32)) ||| (1#64 <<< 32))).advancePC = _
    rfl
  have h6 : (program base).evalInst instructions[6]! a6 = a7 := by
    change (a6.writeReg64 .x0 (0#64 + product)).advancePC = _
    rw [BitVec.zero_add]
  have h7 : (program base).evalInst instructions[7]! a7 = a8 := by
    change (a7.writeReg64 .x0 ((product >>> 5) &&& 0xffffffff#64)).advancePC = _
    rw [extract_value, machineIndex _ _ entry.layout entry.offsetValid]
    rfl
  have h8 : (program base).evalInst instructions[8]! a8 = a9 :=
    store base a8 .x0 x2 (by decide) entry.outputWritable
  have h9 : (program base).evalInst instructions[9]! a9 = a10 := rfl
  have h10 : (program base).evalInst instructions[10]! a10 = a11 := rfl
  have written : HasImage base (referenceMemory s) := preserve_code base s entry (resultIndex s)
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
  have step0 : Step (program base) a0 a1 := by
    rw [← h0]
    exact retireAt 0 entry.loaded entry.running pc0
  have obs0 : ObservedStep (program base) a0 a1
      (eventAt base (s.readReg64 .x1) (tableField s) (s.readReg64 x2) 0) := by
    rw [← h0]
    refine observeAt 0 entry.loaded entry.running pc0 ?_ ?_
    · change s.mem.canRead (s.readReg64 .x1 + 0#64) 8 = true
      simpa only [BitVec.add_zero] using entry.indexReadable
    · change (a0.pc, some ((s.readReg64 .x1 + 0#64), 8)) = _
      rw [pc0]
      simp [eventAt, BitVec.add_zero] <;> rfl
  have step1 : Step (program base) a1 a2 := by
    rw [← h1]
    exact retireAt 1 entry.loaded entry.running pc1
  have obs1 : ObservedStep (program base) a1 a2
      (eventAt base (s.readReg64 .x1) (tableField s) (s.readReg64 x2) 1) := by
    rw [← h1]
    refine observeAt 1 entry.loaded entry.running pc1 ?_ ?_
    · exact entry.tableReadable
    · change (a1.pc, some (tableField s, 8)) = _
      rw [pc1]
      rfl
  have step2 : Step (program base) a2 a3 := by
    rw [← h2]
    exact retireAt 2 entry.loaded entry.running pc2
  have obs2 : ObservedStep (program base) a2 a3
      (eventAt base (s.readReg64 .x1) (tableField s) (s.readReg64 x2) 2) := by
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
      (eventAt base (s.readReg64 .x1) (tableField s) (s.readReg64 x2) 3) := by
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
      (eventAt base (s.readReg64 .x1) (tableField s) (s.readReg64 x2) 4) := by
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
      (eventAt base (s.readReg64 .x1) (tableField s) (s.readReg64 x2) 5) := by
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
      (eventAt base (s.readReg64 .x1) (tableField s) (s.readReg64 x2) 6) := by
    rw [← h6]
    refine observeAt 6 entry.loaded entry.running pc6 ?_ ?_
    · trivial
    · change (a6.pc, none) = _
      rw [pc6]
      rfl
  have step7 : Step (program base) a7 a8 := by
    rw [← h7]
    exact retireAt 7 entry.loaded entry.running pc7
  have obs7 : ObservedStep (program base) a7 a8
      (eventAt base (s.readReg64 .x1) (tableField s) (s.readReg64 x2) 7) := by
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
      (eventAt base (s.readReg64 .x1) (tableField s) (s.readReg64 x2) 8) := by
    rw [← h8]
    refine observeAt 8 entry.loaded entry.running pc8 ?_ ?_
    · change s.mem.canWrite (s.readReg64 x2 + 0#64) 8 = true
      simpa only [BitVec.add_zero] using entry.outputWritable
    · change (a8.pc, some ((s.readReg64 x2 + 0#64), 8)) = _
      rw [pc8]
      simp [eventAt, BitVec.add_zero] <;> rfl
  have step9 : Step (program base) a9 a10 := by
    rw [← h9]
    exact retireAt 9 written entry.running pc9
  have obs9 : ObservedStep (program base) a9 a10
      (eventAt base (s.readReg64 .x1) (tableField s) (s.readReg64 x2) 9) := by
    rw [← h9]
    refine observeAt 9 written entry.running pc9 ?_ ?_
    · trivial
    · change (a9.pc, none) = _
      rw [pc9]
      rfl
  have step10 : Step (program base) a10 a11 := by
    rw [← h10]
    exact retireAt 10 written entry.running pc10
  have obs10 : ObservedStep (program base) a10 a11
      (eventAt base (s.readReg64 .x1) (tableField s) (s.readReg64 x2) 10) := by
    rw [← h10]
    refine observeAt 10 written entry.running pc10 ?_ ?_
    · trivial
    · change (a10.pc, none) = _
      rw [pc10]
      rfl

  refine ⟨a11, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  · exact .step step0 <| .step step1 <| .step step2 <| .step step3 <| .step step4 <| .step step5 <| .step step6 <| .step step7 <| .step step8 <| .step step9 <| .step step10 <| .refl _
  · exact .next obs0 <| .next obs1 <| .next obs2 <| .next obs3 <| .next obs4 <| .next obs5 <| .next obs6 <| .next obs7 <| .next obs8 <| .next obs9 <| .next obs10 <| .done _
  · intro i keep
    have k0 : i ≠ 0#5 := by simp_all
    have k1 : i ≠ 1#5 := by simp_all
    have k3 : i ≠ 3#5 := by simp_all
    simp [a11, a10, a9, a8, a7, a6, a5, a4, a3, a2, a1, a0, x3, Reg.x0, Reg.x1,
      State.readReg64, State.writeReg64, State.setPC, State.advancePC, State.setMem,
      RegFile.read, RegFile.write, k0, k1, k3, Ne.symm k0, Ne.symm k1, Ne.symm k3]

end Libp2p.StreamIndex.ARM64
