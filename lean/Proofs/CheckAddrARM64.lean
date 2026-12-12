import Requirements.CheckAddrARM64
import Proofs.ShellSizeARM64Steps

namespace Libp2p.CheckAddr.ARM64
open Arm64
open Libp2p.VarintLength.ARM64 (StepsN ambient write64_outside)
open Libp2p.ShellSize.ARM64 (load move madd store ret)
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2600000

private theorem retireAt {base : BitVec 64} {s : State} (i : Fin 10)
    (loaded : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = base + BitVec.ofNat 64 (4 * i.val)) :
    Step (program base) s ((program base).evalInst instructions[i.val]! s) := by
  apply Step.exec running
  rw [pc]
  have bound : i.val < instructions.length := i.isLt
  simpa only [getElem!_pos instructions i.val bound] using fetch_instruction loaded i

private theorem observeAt {base state : BitVec 64} {s : State} (i : Fin 10)
    (loaded : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = base + BitVec.ofNat 64 (4 * i.val))
    (grant : accessGranted s instructions[i.val]!)
    (event : observe s instructions[i.val]! = eventAt base state i.val) :
    ObservedStep (program base) s ((program base).evalInst instructions[i.val]! s)
      (eventAt base state i.val) := by
  rw [← event]
  have bound : i.val < instructions.length := i.isLt
  rw [getElem!_pos instructions i.val bound] at grant ⊢
  apply ObservedStep.exec running _ (List.getElem_mem bound) grant
  rw [pc]
  exact fetch_instruction loaded i


private theorem subtractionZero (x : Addr) : (AddWithCarry64 x (~~~0#64) true).1 = x := by
  change (1#65 + ((~~~0#64).setWidth 65 + x.setWidth 65)).setWidth 64 = _
  rw [BitVec.setWidth_add _ _ (by decide), BitVec.setWidth_add _ _ (by decide)]
  simp only [BitVec.setWidth_setWidth_of_le _ (by decide : 64 ≤ 65), BitVec.setWidth_eq]
  change 1#64 + (0xffffffffffffffff#64 + x) = _
  rw [← BitVec.add_assoc]
  exact BitVec.zero_add x

theorem executes (base : Addr) (s : State) (entry : Entry base s) :
    ∃ final, StepsN (program base) 10 s final ∧ Retires (program base) (callTrace base s) s final ∧
      final.readReg64 .x0 = referenceStatus s ∧ final.pc = s.readReg64 .lr ∧ final.sp = s.sp ∧
      final.status = s.status ∧ final.trace = s.trace ∧ final.mem = s.mem ∧ ambient final = ambient s ∧
      (∀ i : BitVec 5, i ∉ [0#5, 1#5, 2#5] → final.readReg64 (.gpr i) = s.readReg64 (.gpr i)) := by
  let reason := badBits (familyWord s) (portWord s)
  let a0 := s
  let a1 := (a0.writeReg64 x1 (familyWord s)).advancePC
  let a2 := (a1.writeReg64 x2 (portWord s)).advancePC
  let a3 := (a2.writeReg64 x1 (familyWord s &&& 0xfffffffffffffffd#64)).advancePC
  let a4 := (a3.writeReg64 x1 ((familyWord s &&& 0xfffffffffffffffd#64) ^^^ 4#64)).advancePC
  let a5 := (a4.writeReg64 x2 (portWord s >>> (16 : Nat))).advancePC
  let a6 := (a5.writeReg64 x1 reason).advancePC
  let a7 := (a6.setPState (AddWithCarry64 reason (~~~0#64) true).2).advancePC
  let failed : Addr := if reason = 0#64 then 0#64 else 1#64
  let a8 := (a7.writeReg64 .x0 failed).advancePC
  let a9 := (a8.writeReg64 .x0 (referenceStatus s)).advancePC
  let a10 := a9.setPC (s.readReg64 .lr)
  have h0 : (program base).evalInst instructions[0]! a0 = a1 :=
    load base a0 x1 0 entry.familyReadable
  have h1 : (program base).evalInst instructions[1]! a1 = a2 :=
    load base a1 x2 8 entry.portReadable
  have h2 : (program base).evalInst instructions[2]! a2 = a3 := rfl
  have h3 : (program base).evalInst instructions[3]! a3 = a4 := rfl
  have h4 : (program base).evalInst instructions[4]! a4 = a5 := rfl
  have h5 : (program base).evalInst instructions[5]! a5 = a6 := by
    change (a5.writeReg64 x1 (((familyWord s &&& 0xfffffffffffffffd#64) ^^^ 4#64) |||
      ((portWord s >>> (16 : Nat)) <<< (0 : Nat)))).advancePC = _
    rw [BitVec.shiftLeft_zero]
    rfl
  have h6 : (program base).evalInst instructions[6]! a6 = a7 := rfl
  have h7 : (program base).evalInst instructions[7]! a7 = a8 := by
    change (a7.writeReg64 .x0
      (if (AddWithCarry64 reason (~~~0#64) true).1 == 0#64 then 0#64 else 1#64)).advancePC = _
    rw [subtractionZero]
    by_cases good : reason = 0#64 <;> simp [good, failed, a8]
  have h8 : (program base).evalInst instructions[8]! a8 = a9 := by
    change (a8.writeReg64 .x0 (evalBitfield .W64 .UBFM failed failed 63 62)).advancePC = _
    unfold a9

    rw [show referenceStatus s = (if reason = 0#64 then 0#64 else 2#64) from (scalar_status _ _).symm]
    by_cases good : reason = 0#64 <;> simp [good, failed] <;> rfl
  have h9 : (program base).evalInst instructions[9]! a9 = a10 := rfl
  have pc0 : a0.pc = base + BitVec.ofNat 64 (4 * 0) := by
    simpa using entry.pc
  have pc1 : a1.pc = base + BitVec.ofNat 64 (4 * 1) := by
    change a0.pc + 4 = _
    rw [pc0, BitVec.add_assoc]
    rfl
  have pc2 : a2.pc = base + BitVec.ofNat 64 (4 * 2) := by
    change a1.pc + 4 = _
    rw [pc1, BitVec.add_assoc]
    rfl
  have pc3 : a3.pc = base + BitVec.ofNat 64 (4 * 3) := by
    change a2.pc + 4 = _
    rw [pc2, BitVec.add_assoc]
    rfl
  have pc4 : a4.pc = base + BitVec.ofNat 64 (4 * 4) := by
    change a3.pc + 4 = _
    rw [pc3, BitVec.add_assoc]
    rfl
  have pc5 : a5.pc = base + BitVec.ofNat 64 (4 * 5) := by
    change a4.pc + 4 = _
    rw [pc4, BitVec.add_assoc]
    rfl
  have pc6 : a6.pc = base + BitVec.ofNat 64 (4 * 6) := by
    change a5.pc + 4 = _
    rw [pc5, BitVec.add_assoc]
    rfl
  have pc7 : a7.pc = base + BitVec.ofNat 64 (4 * 7) := by
    change a6.pc + 4 = _
    rw [pc6, BitVec.add_assoc]
    rfl
  have pc8 : a8.pc = base + BitVec.ofNat 64 (4 * 8) := by
    change a7.pc + 4 = _
    rw [pc7, BitVec.add_assoc]
    rfl
  have pc9 : a9.pc = base + BitVec.ofNat 64 (4 * 9) := by
    change a8.pc + 4 = _
    rw [pc8, BitVec.add_assoc]
    rfl
  let event := eventAt base (s.readReg64 .x0)
  have t0 : Step (program base) a0 a1 := by
    rw [← h0]
    exact retireAt 0 entry.loaded entry.running pc0
  have o0 : ObservedStep (program base) a0 a1 (event 0) := by
    rw [← h0]
    apply observeAt 0 (s := a0) entry.loaded entry.running pc0
    · exact entry.familyReadable
    · change (a0.pc, some (s.readReg64 .x0 + 0#64, 8)) = _
      rw [pc0]
      rw [BitVec.add_zero (s.readReg64 .x0)]
      rfl
  have t1 : Step (program base) a1 a2 := by
    rw [← h1]
    exact retireAt 1 entry.loaded entry.running pc1
  have o1 : ObservedStep (program base) a1 a2 (event 1) := by
    rw [← h1]
    apply observeAt 1 (s := a1) entry.loaded entry.running pc1
    · exact entry.portReadable
    · change (a1.pc, some (s.readReg64 .x0 + 8#64, 8)) = _
      rw [pc1]
      rfl
  have t2 : Step (program base) a2 a3 := by
    rw [← h2]
    exact retireAt 2 entry.loaded entry.running pc2
  have o2 : ObservedStep (program base) a2 a3 (event 2) := by
    rw [← h2]
    apply observeAt 2 (s := a2) entry.loaded entry.running pc2
    · trivial
    · change (a2.pc, none) = _
      rw [pc2]
      rfl
  have t3 : Step (program base) a3 a4 := by
    rw [← h3]
    exact retireAt 3 entry.loaded entry.running pc3
  have o3 : ObservedStep (program base) a3 a4 (event 3) := by
    rw [← h3]
    apply observeAt 3 (s := a3) entry.loaded entry.running pc3
    · trivial
    · change (a3.pc, none) = _
      rw [pc3]
      rfl
  have t4 : Step (program base) a4 a5 := by
    rw [← h4]
    exact retireAt 4 entry.loaded entry.running pc4
  have o4 : ObservedStep (program base) a4 a5 (event 4) := by
    rw [← h4]
    apply observeAt 4 (s := a4) entry.loaded entry.running pc4
    · trivial
    · change (a4.pc, none) = _
      rw [pc4]
      rfl
  have t5 : Step (program base) a5 a6 := by
    rw [← h5]
    exact retireAt 5 entry.loaded entry.running pc5
  have o5 : ObservedStep (program base) a5 a6 (event 5) := by
    rw [← h5]
    apply observeAt 5 (s := a5) entry.loaded entry.running pc5
    · trivial
    · change (a5.pc, none) = _
      rw [pc5]
      rfl
  have t6 : Step (program base) a6 a7 := by
    rw [← h6]
    exact retireAt 6 entry.loaded entry.running pc6
  have o6 : ObservedStep (program base) a6 a7 (event 6) := by
    rw [← h6]
    apply observeAt 6 (s := a6) entry.loaded entry.running pc6
    · trivial
    · change (a6.pc, none) = _
      rw [pc6]
      rfl
  have t7 : Step (program base) a7 a8 := by
    rw [← h7]
    exact retireAt 7 entry.loaded entry.running pc7
  have o7 : ObservedStep (program base) a7 a8 (event 7) := by
    rw [← h7]
    apply observeAt 7 (s := a7) entry.loaded entry.running pc7
    · trivial
    · change (a7.pc, none) = _
      rw [pc7]
      rfl
  have t8 : Step (program base) a8 a9 := by
    rw [← h8]
    exact retireAt 8 entry.loaded entry.running pc8
  have o8 : ObservedStep (program base) a8 a9 (event 8) := by
    rw [← h8]
    apply observeAt 8 (s := a8) entry.loaded entry.running pc8
    · trivial
    · change (a8.pc, none) = _
      rw [pc8]
      rfl
  have t9 : Step (program base) a9 a10 := by
    rw [← h9]
    exact retireAt 9 entry.loaded entry.running pc9
  have o9 : ObservedStep (program base) a9 a10 (event 9) := by
    rw [← h9]
    apply observeAt 9 (s := a9) entry.loaded entry.running pc9
    · trivial
    · change (a9.pc, none) = _
      rw [pc9]
      rfl
  have kept (i : BitVec 5) (outside : i ∉ [0#5, 1#5, 2#5]) :
      a10.readReg64 (.gpr i) = s.readReg64 (.gpr i) := by
    have nz0 : i ≠ 0#5 := by intro h; exact outside (by simp [h])
    have nz1 : i ≠ 1#5 := by intro h; exact outside (by simp [h])
    have nz2 : i ≠ 2#5 := by intro h; exact outside (by simp [h])
    simp [a10, a9, a8, a7, a6, a5, a4, a3, a2, a1, a0, x1, x2, Reg.x0,
      State.readReg64, State.writeReg64, State.setPState, State.setPC, State.advancePC,
      RegFile.read, RegFile.write, nz0, nz1, nz2, Ne.symm nz0, Ne.symm nz1, Ne.symm nz2]
  refine ⟨a10, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, kept⟩
  · exact .step t0 <| .step t1 <| .step t2 <| .step t3 <| .step t4 <| .step t5 <| .step t6 <| .step t7 <| .step t8 <| .step t9 <| .refl _
  · exact .next o0 <| .next o1 <| .next o2 <| .next o3 <| .next o4 <| .next o5 <| .next o6 <| .next o7 <| .next o8 <| .next o9 <| .done _

end Libp2p.CheckAddr.ARM64
