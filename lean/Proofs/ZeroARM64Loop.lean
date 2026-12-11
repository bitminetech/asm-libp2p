import Proofs.ZeroARM64Steps

namespace Libp2p.Zero.ARM64

open Arm64
open Libp2p.VarintLength.ARM64 (compareFlags)

theorem single {base : Address} {s t : State} (i : Site)
    (loaded : ImageLoaded base s.mem) (live : s.status = .Running)
    (atPC : s.pc = pcAt base i) (effect : (program base).evalInst instructions[i.val]! s = t) :
    Run base [i] s t := by
  rw [getElem!_pos instructions i.val i.isLt] at effect
  rw [← effect]
  exact .step (step_instruction loaded live i atPC) (.done _)

theorem bytePass {base : Address} {s : State}
    (image : ImageLoaded base s.mem) (live : s.status = .Running)
    (entry : s.pc = pcAt base 17) (nonzero : s.readReg64 .x4 ≠ 0#64)
    (grant : s.mem.canWrite (s.readReg64 .x1) 1 = true)
    (after : ImageLoaded base (s.mem.write8 (s.readReg64 .x1) 0)) :
    ∃ t, Run base [17, 18, 19, 20, 21] s t ∧ t.pc = pcAt base 17 ∧
      t.mem = s.mem.write8 (s.readReg64 .x1) 0 ∧ t.status = s.status ∧
      t.readReg64 .lr = s.readReg64 .lr ∧
      t.readReg64 .x1 = s.readReg64 .x1 + 1#64 ∧
      t.readReg64 .x4 = s.readReg64 .x4 - 1#64 := by
  let tested := s.advancePC
  let stored := (tested.setMem (tested.mem.write8 (tested.readReg64 .x1) 0)).advancePC
  let advanced := (stored.writeReg64 .x1 (stored.readReg64 .x1 + 1#64)).advancePC
  let left := (advanced.writeReg64 .x4 (advanced.readReg64 .x4 - 1#64)).advancePC
  have first : Run base [17] s tested := single 17 image live entry (by
    change (program base).evalInst instructions[17]! s = tested
    rw [byteGuard, if_neg nonzero])
  have second : Run base [18] tested stored := single 18 image live (by
    change s.pc + 4#64 = pcAt base 18
    rw [entry]; simp only [pcAt, BitVec.add_assoc]; rfl) (storeByte base tested grant)
  have third : Run base [19] stored advanced := single 19 after live (by
    change s.pc + 4#64 + 4#64 = pcAt base 19
    rw [entry]; simp only [pcAt, BitVec.add_assoc]; rfl) (by
    change (program base).evalInst (.addSubImm .W64 .ADD .x1 .x1 1 false) stored = advanced
    change (stored.writeReg64 .x1 (AddWithCarry64 (stored.readReg64 .x1) 1 false).1).advancePC = _
    unfold advanced
    congr 2
    simp [AddWithCarry64, BitVec.setWidth_add, BitVec.add_comm])
  have fourth : Run base [20] advanced left := single 20 after live (by
    change s.pc + 4#64 + 4#64 + 4#64 = pcAt base 20
    rw [entry]; simp only [pcAt, BitVec.add_assoc]; rfl) (subByte base advanced)
  have fifth : Run base [21] left (left.setPC (pcAt base 17)) :=
    single 21 after live (by
      change s.pc + 4#64 + 4#64 + 4#64 + 4#64 = pcAt base 21
      rw [entry]; simp only [pcAt, BitVec.add_assoc]; rfl) (by
      change left.setPC (left.pc + 18446744073709551600#64) = _
      apply congrArg left.setPC
      change s.pc + 4#64 + 4#64 + 4#64 + 4#64 + 18446744073709551600#64 = _
      rw [entry]; simp only [pcAt, BitVec.add_assoc]; rfl)
  exact ⟨_, first.trans (second.trans (third.trans (fourth.trans fifth))),
    rfl, rfl, rfl, rfl, rfl, rfl⟩

set_option maxHeartbeats 1500000 in
theorem wordPass {base : Address} {s : State}
    (image : ImageLoaded base s.mem) (live : s.status = .Running)
    (entry : s.pc = pcAt base 11) (enough : 8 ≤ (s.readReg64 .x4).toNat)
    (grant : s.mem.canWrite (s.readReg64 .x1) 8 = true)
    (after : ImageLoaded base (s.mem.write64 (s.readReg64 .x1) 0)) :
    ∃ t, Run base [11, 12, 13, 14, 15, 16] s t ∧ t.pc = pcAt base 11 ∧
      t.mem = s.mem.write64 (s.readReg64 .x1) 0 ∧ t.status = s.status ∧
      t.readReg64 .lr = s.readReg64 .lr ∧
      t.readReg64 .x1 = s.readReg64 .x1 + 8#64 ∧
      t.readReg64 .x4 = s.readReg64 .x4 - 8#64 := by
  let flags := (s.setPState (compareFlags (s.readReg64 .x4) 8)).advancePC
  let tested := flags.advancePC
  let stored := (tested.setMem (tested.mem.write64 (tested.readReg64 .x1) 0)).advancePC
  let advanced := (stored.writeReg64 .x1 (stored.readReg64 .x1 + 8#64)).advancePC
  let left := (advanced.writeReg64 .x4 (advanced.readReg64 .x4 - 8#64)).advancePC
  have first : Run base [11] s flags := single 11 image live entry (by rfl)
  have branch : Run base [12] flags tested := single 12 image live (by
    change s.pc + 4#64 = pcAt base 12
    rw [entry]; simp only [pcAt, BitVec.add_assoc]; rfl) (by
    have effect := wordGuard base s
    dsimp only at effect
    rw [if_neg (Nat.not_lt.mpr enough)] at effect
    exact effect)
  have second : Run base [13] tested stored := single 13 image live (by
    change s.pc + 4#64 + 4#64 = pcAt base 13
    rw [entry]; simp only [pcAt, BitVec.add_assoc]; rfl) (storeWord base tested grant)
  have third : Run base [14] stored advanced := single 14 after live (by
    change s.pc + 4#64 + 4#64 + 4#64 = pcAt base 14
    rw [entry]; simp only [pcAt, BitVec.add_assoc]; rfl) (by
    change (program base).evalInst (.addSubImm .W64 .ADD .x1 .x1 8 false) stored = advanced
    change (stored.writeReg64 .x1 (AddWithCarry64 (stored.readReg64 .x1) 8 false).1).advancePC = _
    unfold advanced
    congr 2
    simp [AddWithCarry64, BitVec.setWidth_add, BitVec.add_comm])
  have fourth : Run base [15] advanced left := single 15 after live (by
    change s.pc + 4#64 + 4#64 + 4#64 + 4#64 = pcAt base 15
    rw [entry]; simp only [pcAt, BitVec.add_assoc]; rfl) (subWord base advanced)
  have fifth : Run base [16] left (left.setPC (pcAt base 11)) :=
    single 16 after live (by
      change s.pc + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 = pcAt base 16
      rw [entry]; simp only [pcAt, BitVec.add_assoc]; rfl) (by
      change left.setPC (left.pc + 18446744073709551596#64) = _
      apply congrArg left.setPC
      change s.pc + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 + 18446744073709551596#64 = _
      rw [entry]; simp only [pcAt, BitVec.add_assoc]; rfl)
  exact ⟨_, first.trans (branch.trans (second.trans (third.trans (fourth.trans fifth)))),
    rfl, rfl, rfl, rfl, rfl, rfl⟩

end Libp2p.Zero.ARM64
