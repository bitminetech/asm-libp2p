import Requirements.BehaviourPenaltyARM64Equal
import Proofs.BehaviourPenaltyARM64Steps
import Proofs.VarintLengthARM64

namespace Libp2p.BehaviourPenalty.ARM64

open Arm64

set_option maxRecDepth 100000
set_option maxHeartbeats 1700000

private theorem atSite {base : BitVec 64} {s next final : State} {trace : List Access}
    (i : Fin 7) (image : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = base + BitVec.ofNat 64 (4 * i.val))
    (access : accessGranted s instructions[i.val])
    {event : Access} (observed : observe s instructions[i.val] = event)
    (evaluated : (program base).evalInst instructions[i.val] s = next)
    (suffix : Retires (program base) trace next final) : Retires (program base) (event :: trace) s final := by
  rw [← observed]
  rw [← evaluated] at suffix
  refine .next (.exec running ?_ ?_ access) suffix
  · rw [pc]
    exact fetch image i
  · exact List.getElem_mem _

private theorem write_loaded {base ptr : BitVec 64} {m : Memory} (v : BitVec 64)
    (loaded : HasImage base m)
    (disjoint : ∀ (i : Fin 7) (j : Fin 4) (k : Fin 8),
      base + BitVec.ofNat 64 (4 * i.val) + BitVec.ofNat 64 j.val ≠ ptr + BitVec.ofNat 64 k.val) :
    HasImage base (m.write64 ptr v) := by
  intro i
  obtain ⟨aligned, executable, word⟩ := loaded i
  have cell (j : Fin 4) := Libp2p.VarintLength.ARM64.write64_outside m ptr
    (base + BitVec.ofNat 64 (4 * i.val) + BitVec.ofNat 64 j.val) v (disjoint i j)
  have h0 := cell 0
  have h1 := cell 1
  have h2 := cell 2
  have h3 := cell 3
  change (m.write64 ptr v).cells (base + BitVec.ofNat 64 (4 * i.val) + 0#64) = _ at h0
  change (m.write64 ptr v).cells (base + BitVec.ofNat 64 (4 * i.val) + 1#64) = _ at h1
  change (m.write64 ptr v).cells (base + BitVec.ofNat 64 (4 * i.val) + 2#64) = _ at h2
  change (m.write64 ptr v).cells (base + BitVec.ofNat 64 (4 * i.val) + 3#64) = _ at h3
  simp only [BitVec.add_zero, BitVec.add_assoc] at h0 h1 h2 h3
  exact ⟨aligned,
    by simpa [site, Memory.canExec, Memory.allPerm, Memory.perm, BitVec.add_assoc, h0, h1, h2, h3] using executable,
    by simpa [site, Memory.read32, Memory.read8, BitVec.add_assoc, h0, h1, h2, h3] using word⟩

def operation (counter count : BitVec 64) : BitVec 64 × BitVec 32 :=
  let converted := fixedToFp fpFormat64 true .RNE 0 count
  let sum := fpAdd fpFormat64 .RNE counter converted.1
  (sum.1, converted.2 ||| sum.2)

theorem executes (base : BitVec 64) (s : State) (entry : Entry base s) :
    let effect := operation (counterWord s) (inputWord s)
    ∃ out, Retires (program base) (callTrace base s) s out ∧
      out.mem = s.mem.write64 (s.readReg64 .x0) effect.1 ∧ out.readReg64 .x0 = 0 ∧
      out.pc = s.readReg64 .lr ∧ out.sp = s.sp ∧ out.status = s.status ∧
      retained out = retained s ∧ out.fpsr = s.fpsr ||| effect.2 ∧
      (∀ i : BitVec 5, i ≠ 0 → i ≠ 1 → out.readReg64 (.gpr i) = s.readReg64 (.gpr i)) ∧
      (∀ i : BitVec 5, i ≠ 0 → i ≠ 1 → out.readVReg128 i = s.readVReg128 i) := by
  let s0 := s
  let s1 := (s0.writeReg64 x1 (inputWord s)).advancePC
  let conversion := fixedToFp fpFormat64 true .RNE 0 (inputWord s)
  let s2 := ((s1.writeVReg64 1 conversion.1).orFpsr conversion.2).advancePC
  let s3 := (s2.writeVReg64 0 (counterWord s)).advancePC
  let sum := fpAdd fpFormat64 .RNE (counterWord s) conversion.1
  let s4 := ((s3.writeVReg64 0 sum.1).orFpsr sum.2).advancePC
  let effect := (sum.1, conversion.2 ||| sum.2)
  let s5 := (s4.setMem (s.mem.write64 (s.readReg64 .x0) effect.1)).advancePC
  let s6 := (s5.writeReg64 .x0 0).advancePC
  let s7 := s6.setPC (s.readReg64 .lr)
  have e0 : (program base).evalInst instructions[0] s0 = s1 := loadCount _ _ entry.inputReadable
  have e1 : (program base).evalInst instructions[1] s1 = s2 := by
    rw [convertCount, convert]
    have loadedCount : s1.readReg64 x1 = inputWord s := rfl
    rw [loadedCount]
  have e2 : (program base).evalInst instructions[2] s2 = s3 := loadCounter _ _ entry.counterReadable
  have e3 : (program base).evalInst instructions[3] s3 = s4 := by
    rw [addCounter, add]
    have counter : s3.readVReg64 0 = counterWord s := by
      simp [s3, State.advancePC, State.readVReg64, State.readVReg128,
        State.writeVReg64, State.writeVReg128, VRegFile.read, VRegFile.write]
    have increment : s3.readVReg64 1 = conversion.1 := by
      simp [s3, s2, State.advancePC, State.orFpsr, State.readVReg64, State.readVReg128,
        State.writeVReg64, State.writeVReg128, VRegFile.read, VRegFile.write]
    rw [counter, increment]
  have e4 : (program base).evalInst instructions[4] s4 = s5 := by
    rw [storeCounter base s4 entry.outputWritable]
    have value : s4.readVReg64 0 = sum.1 := by
      simp [s4, State.advancePC, State.orFpsr, State.readVReg64, State.readVReg128,
        State.writeVReg64, State.writeVReg128, VRegFile.read, VRegFile.write]
    rw [value]
    rfl
  have e5 : (program base).evalInst instructions[5] s5 = s6 := rfl
  have e6 : (program base).evalInst instructions[6] s6 = s7 := rfl
  have disjoint (i : Fin 7) (j : Fin 4) (k : Fin 8) :
      base + BitVec.ofNat 64 (4 * i.val) + BitVec.ofNat 64 j.val ≠
        s.readReg64 .x0 + BitVec.ofNat 64 k.val := by
    intro bad
    apply entry.codeSeparate k ⟨4 * i.val + j.val, by omega⟩
    simpa [BitVec.ofNat_add, BitVec.add_assoc] using bad.symm
  have written := write_loaded effect.1 entry.loaded disjoint
  have g0 : accessGranted s0 instructions[0] := by
    change s.mem.canRead (s.readReg64 x1 + 0#64) 8 = true
    simpa using entry.inputReadable
  have g2 : accessGranted s2 instructions[2] := by
    change s.mem.canRead (s.readReg64 .x0 + 0#64) 8 = true
    simpa using entry.counterReadable
  have g4 : accessGranted s4 instructions[4] := by
    change s.mem.canWrite (s.readReg64 .x0 + 0#64) 8 = true
    simpa using entry.outputWritable
  have pc0 : s0.pc = site base 0 := by simpa [site] using entry.pc
  have pc1 : s1.pc = site base 1 := by
    change s0.pc + 4#64 = _
    rw [pc0, site, site, BitVec.add_assoc]
    rfl
  have pc2 : s2.pc = site base 2 := by
    change s1.pc + 4#64 = _
    rw [pc1, site, site, BitVec.add_assoc]
    rfl
  have pc3 : s3.pc = site base 3 := by
    change s2.pc + 4#64 = _
    rw [pc2, site, site, BitVec.add_assoc]
    rfl
  have pc4 : s4.pc = site base 4 := by
    change s3.pc + 4#64 = _
    rw [pc3, site, site, BitVec.add_assoc]
    rfl
  have pc5 : s5.pc = site base 5 := by
    change s4.pc + 4#64 = _
    rw [pc4, site, site, BitVec.add_assoc]
    rfl
  have pc6 : s6.pc = site base 6 := by
    change s5.pc + 4#64 = _
    rw [pc5, site, site, BitVec.add_assoc]
    rfl
  have o0 : observe s0 instructions[0] = traceAt base (s.readReg64 x1) (s.readReg64 .x0) 0 := by
    change (s0.pc, some (s.readReg64 x1 + 0#64, 8)) = _
    simp [traceAt, site, pc0]
  have o1 : observe s1 instructions[1] = traceAt base (s.readReg64 x1) (s.readReg64 .x0) 1 := by
    change (s1.pc, none) = _
    simp [traceAt, site, pc1]
  have o2 : observe s2 instructions[2] = traceAt base (s.readReg64 x1) (s.readReg64 .x0) 2 := by
    change (s2.pc, some (s.readReg64 .x0 + 0#64, 8)) = _
    simp [traceAt, site, pc2]
  have o3 : observe s3 instructions[3] = traceAt base (s.readReg64 x1) (s.readReg64 .x0) 3 := by
    change (s3.pc, none) = _
    simp [traceAt, site, pc3]
  have o4 : observe s4 instructions[4] = traceAt base (s.readReg64 x1) (s.readReg64 .x0) 4 := by
    change (s4.pc, some (s.readReg64 .x0 + 0#64, 8)) = _
    simp [traceAt, site, pc4]
  have o5 : observe s5 instructions[5] = traceAt base (s.readReg64 x1) (s.readReg64 .x0) 5 := by
    change (s5.pc, none) = _
    simp [traceAt, site, pc5]
  have o6 : observe s6 instructions[6] = traceAt base (s.readReg64 x1) (s.readReg64 .x0) 6 := by
    change (s6.pc, none) = _
    simp [traceAt, site, pc6]
  have retired : Retires (program base) (callTrace base s) s s7 := by
    refine atSite (s := s0) (next := s1) 0 entry.loaded entry.running pc0 g0 o0 e0 ?_
    refine atSite (s := s1) (next := s2) 1 entry.loaded entry.running pc1 trivial o1 e1 ?_
    refine atSite (s := s2) (next := s3) 2 entry.loaded entry.running pc2 g2 o2 e2 ?_
    refine atSite (s := s3) (next := s4) 3 entry.loaded entry.running pc3 trivial o3 e3 ?_
    refine atSite (s := s4) (next := s5) 4 entry.loaded entry.running pc4 g4 o4 e4 ?_
    refine atSite (s := s5) (next := s6) 5 written entry.running pc5 trivial o5 e5 ?_
    refine atSite (s := s6) (next := s7) 6 written entry.running pc6 trivial o6 e6 (.done _)
  refine ⟨s7, retired, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · change (s.fpsr ||| conversion.2) ||| sum.2 = s.fpsr ||| (conversion.2 ||| sum.2)
    exact BitVec.or_assoc _ _ _
  · intro i not0 not1
    change i ≠ 0#5 at not0
    change i ≠ 1#5 at not1
    simp [s7, s6, s5, s4, s3, s2, s1, s0, State.readReg64,
      State.writeReg64, State.advancePC, State.setPC, State.setMem, State.orFpsr,
      State.writeVReg64, State.writeVReg128, RegFile.write, RegFile.read, x1, not0, not1]
  · intro i not0 not1
    change i ≠ 0#5 at not0
    change i ≠ 1#5 at not1
    simp [s7, s6, s5, s4, s3, s2, s1, s0,
      State.writeVReg64, State.readVReg128, State.writeVReg128, State.advancePC, State.setPC,
      State.setMem, State.writeReg64, State.orFpsr, VRegFile.read, VRegFile.write, not0, not1]

end Libp2p.BehaviourPenalty.ARM64
