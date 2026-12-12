import Requirements.DecayARM64
import Proofs.DecayARM64Numerics
import Proofs.VarintLengthARM64

namespace Libp2p.Decay.ARM64

open Arm64
open Libp2p.VarintLength.ARM64 (write64_outside)

set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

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
    HasImage base (s.mem.write64 (s.readReg64 .x0) v) := by
  apply write64_loaded _ entry.loaded
  intro i j k
  let pos : Fin 44 := ⟨4 * i.val + j.val, by omega⟩
  have apart := Ne.symm (entry.codeSeparate k pos)
  simpa [pos, BitVec.ofNat_add, BitVec.add_assoc] using apart

private theorem observeAt {base counterAddr factorAddr thresholdAddr : BitVec 64} {s : State} (i : Fin 11)
    (loaded : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = base + BitVec.ofNat 64 (4 * i.val))
    (grant : accessGranted s instructions[i.val]!)
    (event : observe s instructions[i.val]! = eventAt base counterAddr factorAddr thresholdAddr i.val) :
    ObservedStep (program base) s ((program base).evalInst instructions[i.val]! s)
      (eventAt base counterAddr factorAddr thresholdAddr i.val) := by
  rw [← event]
  have bound : i.val < instructions.length := i.isLt
  rw [getElem!_pos instructions i.val bound] at grant ⊢
  apply ObservedStep.exec running _ (List.getElem_mem bound) grant
  rw [pc]
  exact fetch_instruction loaded i


private theorem Retires.append {p : Program} {left right : List Access} {initial middle final : State}
    (headRun : Retires p left initial middle) (suffix : Retires p right middle final) :
    Retires p (left ++ right) initial final := by
  induction headRun with
  | done => exact suffix
  | next step _ ih => exact .next step (ih suffix)

private theorem loadAt (base : Addr) (s : State) (reg v : BitVec 5)
    (grant : s.mem.canRead (s.readReg64 (.gpr reg)) 8 = true) :
    (program base).evalInst (.ldrSimd .D64 v (.Offset (.gpr reg) 0)) s =
      (s.writeVReg64 v (s.mem.read64 (s.readReg64 (.gpr reg)))).advancePC := by
  change (if !s.mem.canRead (s.readReg64 (.gpr reg) + 0#64) 8 then _ else _) = _
  rw [BitVec.add_zero, grant]
  simp only [Bool.not_true, Bool.false_eq_true, if_false]
  change (s.writeVReg128 v ((s.mem.read64 (s.readReg64 (.gpr reg) + 0#64)).zeroExtend 128)).advancePC = _
  rw [BitVec.add_zero]
  rfl

private def product (s : State) : Word := armProduct (counter s) (factor s)

private def multiplyFlags (s : State) : BitVec 32 :=
  (fpMul fpFormat64 .RNE (counter s) (factor s)).2

private def cmp (s : State) : PState :=
  (fpCmp fpFormat64 false (fpAbs fpFormat64 (product s)) (threshold s)).1

private def compareFlags (s : State) : BitVec 32 :=
  (fpCmp fpFormat64 false (fpAbs fpFormat64 (product s)) (threshold s)).2

private theorem product_eq (s : State) : product s = armProduct (counter s) (factor s) := rfl

private theorem cmp_eq (s : State) :
    (cmp s).n = below (product s) (threshold s) := compare_below _ _

private theorem value_eq (s : State) :
    output s = if below (product s) (threshold s) then 0 else product s := rfl

private theorem path_eq (s : State) :
    path s = [0, 1, 2, 3, 4, 5, 6] ++ (if below (product s) (threshold s) then [7] else [])
      ++ [8, 9, 10] := rfl

attribute [local irreducible] product multiplyFlags cmp compareFlags

private theorem executes_first (base : Addr) (s : State) (entry : Entry base s) :
    ∃ after,
      Retires (program base)
        ([0,1,2,3,4,5].map (eventAt base (s.readReg64 .x0) (s.readReg64 .x1) (s.readReg64 x2))) s after ∧
      after.pc = base + 24 ∧ after.mem = s.mem ∧ after.status = s.status ∧ after.regs = s.regs ∧
      after.readVReg64 1 = product s ∧ after.pstate.n = below (product s) (threshold s) ∧
      after.sp = s.sp ∧ after.trace = s.trace ∧
      after.fpsr = (s.fpsr ||| multiplyFlags s) ||| compareFlags s ∧
      (∀ i : BitVec 5, i ∉ [0#5, 1#5, 2#5, 3#5] → after.readVReg128 i = s.readVReg128 i) := by
  let a0 := s
  let a1 := (a0.writeVReg64 1 (counter s)).advancePC
  let a2 := (a1.writeVReg64 0 (factor s)).advancePC
  let a3 := ((a2.writeVReg64 1 (product s)).orFpsr (multiplyFlags s)).advancePC
  let a4 := (a3.writeVReg64 2 (threshold s)).advancePC
  let a5 := (a4.writeVReg64 3 (fpAbs fpFormat64 (product s))).advancePC
  let a6 := ((a5.setPState (cmp s)).orFpsr (compareFlags s)).advancePC
  have cmpN : (cmp s).n = below (product s) (threshold s) := cmp_eq s
  have h0 : (program base).evalInst instructions[0]! a0 = a1 :=
    loadAt base a0 0 1 entry.counterReadable
  have h1 : (program base).evalInst instructions[1]! a1 = a2 :=
    loadAt base a1 1 0 entry.factorReadable
  have narrow (x : Word) : (x.zeroExtend 128).truncate 64 = x := by
    exact BitVec.setWidth_setWidth_of_le x (by decide : 64 ≤ 128)
  have v1 : a2.readVReg64 1 = counter s := narrow _
  have v0 : a2.readVReg64 0 = factor s := narrow _
  have p1 : a4.readVReg64 1 = product s := narrow _
  have t2 : a5.readVReg64 2 = threshold s := narrow _
  have p3 : a5.readVReg64 3 = fpAbs fpFormat64 (product s) := narrow _
  have h2 : (program base).evalInst instructions[2]! a2 = a3 := by
    change ((a2.writeVReg64 1 (fpMul fpFormat64 .RNE (a2.readVReg64 1) (a2.readVReg64 0)).1).orFpsr
      (fpMul fpFormat64 .RNE (a2.readVReg64 1) (a2.readVReg64 0)).2).advancePC = _
    rw [v1, v0, mul_value]
    unfold a3 multiplyFlags
    rw [product_eq]
  have h3 : (program base).evalInst instructions[3]! a3 = a4 :=
    loadAt base a3 2 2 entry.thresholdReadable
  have h4 : (program base).evalInst instructions[4]! a4 = a5 := by
    change (a4.writeVReg64 3 (fpAbs fpFormat64 (a4.readVReg64 1))).advancePC = _
    rw [p1]
  have h5 : (program base).evalInst instructions[5]! a5 = a6 := by
    change ((a5.setPState (evalFpCmp64 false (a5.readVReg64 3) (a5.readVReg64 2))).orFpsr
      (evalFpCmpFlags64 false (a5.readVReg64 3) (a5.readVReg64 2))).advancePC = _
    rw [p3, t2]
    unfold a6 cmp compareFlags
    rfl
  have pc0 : a0.pc = base + BitVec.ofNat 64 (4 * 0) := by simpa using entry.pc
  have pc1 : a1.pc = base + BitVec.ofNat 64 (4 * 1) := by change a0.pc + 4 = _; rw [pc0, BitVec.add_assoc]; rfl
  have pc2 : a2.pc = base + BitVec.ofNat 64 (4 * 2) := by change a1.pc + 4 = _; rw [pc1, BitVec.add_assoc]; rfl
  have pc3 : a3.pc = base + BitVec.ofNat 64 (4 * 3) := by change a2.pc + 4 = _; rw [pc2, BitVec.add_assoc]; rfl
  have pc4 : a4.pc = base + BitVec.ofNat 64 (4 * 4) := by change a3.pc + 4 = _; rw [pc3, BitVec.add_assoc]; rfl
  have pc5 : a5.pc = base + BitVec.ofNat 64 (4 * 5) := by change a4.pc + 4 = _; rw [pc4, BitVec.add_assoc]; rfl
  have pc6 : a6.pc = base + BitVec.ofNat 64 (4 * 6) := by change a5.pc + 4 = _; rw [pc5, BitVec.add_assoc]; rfl
  let site := eventAt base (s.readReg64 .x0) (s.readReg64 .x1) (s.readReg64 x2)
  have memoryGrant (p : Reg) (readable : s.mem.canRead (s.readReg64 p) 8 = true) :
      s.mem.canRead (s.readReg64 p + 0#64) 8 = true := by simpa using readable
  have o0 : ObservedStep (program base) a0 a1 (site 0) := by
    rw [← h0]
    apply observeAt (s := a0) 0 entry.loaded entry.running pc0
    · change s.mem.canRead (s.readReg64 .x0 + 0#64) 8 = true
      exact memoryGrant _ entry.counterReadable
    · change (a0.pc, some (s.readReg64 .x0 + 0#64, 8)) = _; rw [pc0]; simp [eventAt]
  have o1 : ObservedStep (program base) a1 a2 (site 1) := by
    rw [← h1]
    apply observeAt (s := a1) 1 entry.loaded entry.running pc1
    · change s.mem.canRead (s.readReg64 .x1 + 0#64) 8 = true
      exact memoryGrant _ entry.factorReadable
    · change (a1.pc, some (s.readReg64 .x1 + 0#64, 8)) = _; rw [pc1]; simp [eventAt]
  have o2 : ObservedStep (program base) a2 a3 (site 2) := by
    rw [← h2]
    apply observeAt (s := a2) 2 entry.loaded entry.running pc2
    · exact True.intro
    · change (a2.pc, none) = _; rw [pc2]; rfl
  have o3 : ObservedStep (program base) a3 a4 (site 3) := by
    rw [← h3]
    apply observeAt (s := a3) 3 entry.loaded entry.running pc3
    · change s.mem.canRead (s.readReg64 x2 + 0#64) 8 = true
      exact memoryGrant _ entry.thresholdReadable
    · change (a3.pc, some (s.readReg64 x2 + 0#64, 8)) = _; rw [pc3, BitVec.add_zero]; rfl
  have o4 : ObservedStep (program base) a4 a5 (site 4) := by
    rw [← h4]
    apply observeAt (s := a4) 4 entry.loaded entry.running pc4
    · exact True.intro
    · change (a4.pc, none) = _; rw [pc4]; rfl
  have o5 : ObservedStep (program base) a5 a6 (site 5) := by
    rw [← h5]
    apply observeAt (s := a5) 5 entry.loaded entry.running pc5
    · exact True.intro
    · change (a5.pc, none) = _; rw [pc5]; rfl
  have first : Retires (program base) [site 0, site 1, site 2, site 3, site 4, site 5] a0 a6 :=
    .next o0 (.next o1 (.next o2 (.next o3 (.next o4 (.next o5 (.done a6))))))
  refine ⟨a6, first, pc6, rfl, rfl, rfl, narrow (product s), cmpN, rfl, rfl, rfl, ?_⟩
  intro i preserved
  have fixed : i ≠ 0#5 ∧ i ≠ 1#5 ∧ i ≠ 2#5 ∧ i ≠ 3#5 := by simpa using preserved
  have n0 : i ≠ 0 := fixed.1
  have n1 : i ≠ 1 := fixed.2.1
  have n2 : i ≠ 2 := fixed.2.2.1
  have n3 : i ≠ 3 := fixed.2.2.2
  simp only [a6, a5, a4, a3, a2, a1, a0, State.readVReg128, State.advancePC, State.writeVReg64,
    State.writeVReg128, State.orFpsr, State.setPState, VRegFile.read, VRegFile.write,
    n0, n1, n2, n3, if_false]

private theorem executes_prefix (base : Addr) (s : State) (entry : Entry base s) :
    ∃ input, (∀ final,
      Retires (program base)
        ([8,9,10].map (eventAt base (s.readReg64 .x0) (s.readReg64 .x1) (s.readReg64 x2))) input final →
      Retires (program base) (callTrace base s) s final) ∧
      input.pc = base + 32 ∧ input.mem = s.mem ∧ input.status = s.status ∧
      input.regs = s.regs ∧ input.readVReg64 1 = output s ∧ input.sp = s.sp ∧ input.trace = s.trace ∧
      input.fpsr = (s.fpsr ||| multiplyFlags s) ||| compareFlags s ∧
      (∀ i : BitVec 5, i ∉ [0#5, 1#5, 2#5, 3#5] → input.readVReg128 i = s.readVReg128 i) := by
  obtain ⟨a6, first, pc6, m6, s6, regs6, v6, cmpN, sp6, trace6, flags6, vectors6⟩ :=
    executes_first base s entry
  let site := eventAt base (s.readReg64 .x0) (s.readReg64 .x1) (s.readReg64 x2)
  let a7 := a6.advancePC
  let a8 := (a7.writeVReg64 1 0).advancePC
  have load6 : HasImage base a6.mem := by rw [m6]; exact entry.loaded
  have running6 : a6.status = .Running := s6.trans entry.running
  have pc7 : a7.pc = base + BitVec.ofNat 64 (4 * 7) := by
    change a6.pc + 4 = _
    rw [pc6, BitVec.add_assoc]
    rfl
  have pc8 : a8.pc = base + BitVec.ofNat 64 (4 * 8) := by
    change a7.pc + 4 = _
    rw [pc7, BitVec.add_assoc]
    rfl
  have jumped : (a6.setPC (a6.pc + 8)).pc = base + BitVec.ofNat 64 (4 * 8) := by
    change a6.pc + 8 = _
    rw [pc6, BitVec.add_assoc]
    rfl
  have step6 : ObservedStep (program base) a6 ((program base).evalInst instructions[6]! a6) (site 6) :=
    observeAt (s := a6) 6 load6 running6 pc6 trivial (by
      change (a6.pc, none) = _
      rw [pc6]
      rfl)
  have step7 : ObservedStep (program base) a7 a8 (site 7) :=
    observeAt (s := a7) 7 load6 running6 pc7 trivial (by
      change (a7.pc, none) = _
      rw [pc7]
      rfl)
  have branchVal : (program base).evalInst instructions[6]! a6 =
      if below (product s) (threshold s) then a7 else a6.setPC (a6.pc + 8) := by
    change (if !a6.pstate.n then a6.setPC (a6.pc + 8) else a7) = _
    rw [cmpN]
    cases below (product s) (threshold s) <;> rfl
  rw [branchVal] at step6
  by_cases selected : below (product s) (threshold s) = true
  · rw [if_pos selected] at step6
    refine ⟨a8, ?_, pc8, m6, s6, regs6, ?_, sp6, trace6, flags6, ?_⟩
    · intro final tail
      have run := first.append (.next step6 (.next step7 tail))
      unfold callTrace
      rw [path_eq, if_pos selected]
      exact run
    · rw [value_eq, if_pos selected]
      rfl
    · intro i preserved
      have neq : i ≠ 1#5 := fun h => preserved (by simp [h])
      change (if i = 1#5 then 0#128 else a6.readVReg128 i) = _
      rw [if_neg neq]
      exact vectors6 i preserved
  · rw [if_neg selected] at step6
    refine ⟨a6.setPC (a6.pc + 8), ?_, jumped, m6, s6, regs6, ?_, sp6, trace6, flags6, vectors6⟩
    · intro final tail
      have run := first.append (.next step6 tail)
      unfold callTrace
      rw [path_eq, if_neg selected]
      exact run
    · rw [value_eq, if_neg selected]
      exact v6

theorem executes (base : Addr) (s : State) (entry : Entry base s) :
    ∃ final, Retires (program base) (callTrace base s) s final ∧
      final.readReg64 .x0 = 0 ∧ final.pc = s.readReg64 .lr ∧ final.sp = s.sp ∧
      final.status = s.status ∧ final.trace = s.trace ∧ final.mem = referenceMemory s ∧
      final.fpsr = (s.fpsr ||| multiplyFlags s) ||| compareFlags s ∧
      (∀ i : BitVec 5, i ≠ 0 → final.readReg64 (.gpr i) = s.readReg64 (.gpr i)) ∧
      (∀ i : BitVec 5, i ∉ [0#5, 1#5, 2#5, 3#5] → final.readVReg128 i = s.readVReg128 i) := by
  obtain ⟨input, pre, inputPC, inputMem, inputStatus, inputRegisters, inputVal, inputSP,
    inputTrace, inputFlags, inputVectors⟩ := executes_prefix base s entry
  let site := eventAt base (s.readReg64 .x0) (s.readReg64 .x1) (s.readReg64 x2)
  have inputAddr : input.readReg64 .x0 = s.readReg64 .x0 :=
    congrArg (fun regs : RegFile => regs.read 0) inputRegisters
  have inputLR : input.readReg64 .lr = s.readReg64 .lr :=
    congrArg (fun regs : RegFile => regs.read 30) inputRegisters
  let a9 := (input.setMem (referenceMemory s)).advancePC
  let a10 := (a9.writeReg64 .x0 0).advancePC
  let a11 := a10.setPC (s.readReg64 .lr)
  have h8 : (program base).evalInst instructions[8]! input = a9 := by
    change (if !input.mem.canWrite (input.readReg64 .x0 + 0#64) 8 then _ else _) = _
    rw [inputMem, inputAddr, BitVec.add_zero, entry.outputWritable]
    simp only [Bool.not_true, Bool.false_eq_true, if_false]
    change (input.setMem (s.mem.write64 (s.readReg64 .x0 + 0#64) (input.readVReg64 1))).advancePC = _
    rw [BitVec.add_zero, inputVal]
    rfl
  have pc9 : a9.pc = base + BitVec.ofNat 64 (4 * 9) := by change input.pc + 4 = _; rw [inputPC, BitVec.add_assoc]; rfl
  have pc10 : a10.pc = base + BitVec.ofNat 64 (4 * 10) := by change a9.pc + 4 = _; rw [pc9, BitVec.add_assoc]; rfl
  have written := preserve_code base s entry (output s)
  have o8 : ObservedStep (program base) input a9 (site 8) := by
    rw [← h8]
    apply observeAt (s := input) 8 (show HasImage base input.mem by rw [inputMem]; exact entry.loaded) (inputStatus.trans entry.running) inputPC
    · change input.mem.canWrite (input.readReg64 .x0 + 0#64) 8 = true
      rw [inputMem, inputAddr, BitVec.add_zero, entry.outputWritable]
    · change (input.pc, some (input.readReg64 .x0 + 0#64, 8)) = _
      rw [inputPC, inputAddr, BitVec.add_zero]
      rfl
  have o9 : ObservedStep (program base) a9 a10 (site 9) :=
    observeAt (s := a9) 9 written (inputStatus.trans entry.running) pc9 trivial (by
      change (a9.pc, none) = _
      rw [pc9]
      rfl)
  have o10 : ObservedStep (program base) a10 a11 (site 10) := by
    have eq : (program base).evalInst instructions[10]! a10 = a11 := by
      change a10.setPC (a10.readReg64 .lr) = _
      have same : a10.readReg64 .lr = input.readReg64 .lr := rfl
      rw [same, inputLR]
    rw [← eq]
    exact observeAt (s := a10) 10 written (inputStatus.trans entry.running) pc10 trivial (by
      change (a10.pc, none) = _
      rw [pc10]
      rfl)
  refine ⟨a11, pre _ (.next o8 (.next o9 (.next o10 (.done _)))), rfl, rfl,
    inputSP, inputStatus, inputTrace, rfl, inputFlags, ?_, inputVectors⟩
  intro i nonzero
  change (if i == 31#5 then 0 else (input.regs.write 0 0).read i) = _
  rw [inputRegisters]
  have notZero : i ≠ 0#5 := nonzero
  simp [State.readReg64, RegFile.read, RegFile.write, notZero]

end Libp2p.Decay.ARM64
