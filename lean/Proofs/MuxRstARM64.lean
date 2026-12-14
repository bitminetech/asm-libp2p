import Proofs.MuxRstARM64Steps
import Proofs.VarintLengthARM64Concurrency

namespace Libp2p.MuxRst.ARM64
open Arm64
open Libp2p.VarintLength.ARM64 (ambient compareFlags compare_carry write64_outside write8_allPerm)

set_option linter.unusedSimpArgs false
set_option maxRecDepth 5000
set_option maxHeartbeats 12000000

private theorem observeAt {base : Addr} {initial s t : State} {count : Word} (i : Fin 10)
    (loaded : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = base + BitVec.ofNat 64 (4 * i.val))
    (grant : accessGranted s instructions[i.val])
    (event : observe s instructions[i.val] = eventAt base initial count i.val)
    (transition : effect i s = t) :
    ObservedStep (program base) s t (eventAt base initial count i.val) := by
  rw [← transition, ← instruction_effect base i s grant, ← event]
  apply ObservedStep.exec running _ (List.getElem_mem _ ) grant
  rw [pc]
  exact fetch_instruction loaded i

theorem write32_outside (m : Memory) (p a : Addr) (v : BitVec 32)
    (apart : ∀ j : Fin 4, a ≠ p + BitVec.ofNat 64 j.val) :
    (m.write32 p v).cells a = m.cells a := by
  have h0 := apart 0
  have h1 := apart 1
  have h2 := apart 2
  have h3 := apart 3
  change a ≠ p + 0#64 at h0
  change a ≠ p + 1#64 at h1
  change a ≠ p + 2#64 at h2
  change a ≠ p + 3#64 at h3
  simp only [BitVec.add_zero] at h0
  simp [Memory.write32, Memory.write8, h0, h1, h2, h3]

private theorem image_transport {base : Addr} {m n : Memory} (image : HasImage base m)
    (equal : ∀ j : Fin (4 * words.length),
      n.cells (base + BitVec.ofNat 64 j.val) = m.cells (base + BitVec.ofNat 64 j.val)) :
    HasImage base n := by
  intro i
  obtain ⟨alignment, execute, bytes⟩ := image i
  have cell (j : Fin 4) :
      n.cells (base + BitVec.ofNat 64 (4 * i.val) + BitVec.ofNat 64 j.val) =
      m.cells (base + BitVec.ofNat 64 (4 * i.val) + BitVec.ofNat 64 j.val) := by
    simpa only [BitVec.ofNat_add, BitVec.add_assoc] using equal ⟨4 * i.val + j.val, by omega⟩
  have h0 := cell 0
  have h1 := cell 1
  have h2 := cell 2
  have h3 := cell 3
  change n.cells (_ + 0#64) = m.cells (_ + 0#64) at h0
  change n.cells (_ + 1#64) = m.cells (_ + 1#64) at h1
  change n.cells (_ + 2#64) = m.cells (_ + 2#64) at h2
  change n.cells (_ + 3#64) = m.cells (_ + 3#64) at h3
  simp only [BitVec.add_zero, BitVec.add_assoc] at h0 h1 h2 h3
  exact ⟨alignment,
    by simpa [Memory.canExec, Memory.allPerm, Memory.perm, Memory.rawPerm, BitVec.add_assoc, h0, h1, h2, h3] using execute,
    by simpa [Memory.read32, Memory.read8, BitVec.add_assoc, h0, h1, h2, h3] using bytes⟩

private theorem state_code_apart {base : Addr} {s : State} {count : Word} {reset : ResetWord} (entry : Entry base s count reset)
    {p n : Nat} (inside : p + n ≤ queueBytes) (j : Fin (4 * words.length)) (k : Fin n) :
    base + BitVec.ofNat 64 j.val ≠ stateAddr s p + BitVec.ofNat 64 k.val := by
  simpa only [stateAddr, BitVec.ofNat_add, BitVec.add_assoc] using
    (entry.codeSeparate ⟨p + k.val, by omega⟩ j).symm

private theorem slot_address (addr count : Addr) :
    addr + 8 + (count <<< (2 : Nat)) = addr + BitVec.ofNat 64 (slotOffset count) := by
  rw [BitVec.shiftLeft_eq_mul_twoPow]
  change addr + 8#64 + count * 4#64 = addr + BitVec.ofNat 64 (8 + 4 * count.toNat)
  rw [BitVec.ofNat_add, BitVec.ofNat_mul, BitVec.ofNat_toNat]
  rw [BitVec.mul_comm (4#64), BitVec.add_assoc]
  rfl

theorem executes (base : Addr) (s : State) (count : Word) (reset : ResetWord)
    (entry : Entry base s count reset) :
    ∃ final, Retires (program base) (callTrace base s count) s final ∧
      final.readReg64 .x0 = 0 ∧ final.pc = s.readReg64 .lr ∧ final.sp = s.sp ∧
      final.status = s.status ∧ final.trace = s.trace ∧ final.mem = referenceMemory s count reset ∧
      ambient final = ambient s ∧
      (∀ i : BitVec 5, i ∉ [0#5, 1#5, 2#5, 3#5] →
        final.readReg64 (.gpr i) = s.readReg64 (.gpr i)) := by
  let a0 := s
  let a1 := write a0 x2 count
  let a2 := (a1.setPState (compareFlags count 6)).advancePC
  have pc0 : a0.pc = base + 0#64 := by simpa using entry.pc
  have pc1 : a1.pc = base + 4#64 := by
    change a0.pc + 4#64 = _
    rw [pc0, BitVec.add_assoc]
    rfl
  have pc2 : a2.pc = base + 8#64 := by
    change a1.pc + 4#64 = _
    rw [pc1, BitVec.add_assoc]
    rfl
  have o0 := observeAt 0 (initial := s) (count := count) (s := a0) (t := a1)
    entry.loaded entry.running pc0 entry.countReadable (by
      change (a0.pc, _) = (base + 0#64, _)
      rw [pc0]
      rfl) (by
      have loaded := entry.countWord
      change s.mem.read64 (s.readReg64 .x0 + 0#64) = count at loaded
      rw [BitVec.add_zero] at loaded
      change write a0 x2 (s.mem.read64 (s.readReg64 .x0)) = _
      rw [loaded])
  have o1 := observeAt 1 (initial := s) (count := count) (s := a1) (t := a2)
    entry.loaded entry.running pc1 trivial (by
      change (a1.pc, _) = (base + 4#64, _)
      rw [pc1]
      rfl) rfl
  by_cases room : hasRoom count = true
  · let a3 := a2.advancePC
    let a4 := write a3 x1 (reset.setWidth 64)
    let a5 := write a4 x3 (s.readReg64 .x0 + 8)
    let a6 := (a5.setMem (s.mem.write32 (slotAddr s count) reset)).advancePC
    let a7 := write a6 x2 (count + 1)
    let a8 := (a7.setMem (a7.mem.write64 (stateAddr s 0) (count + 1))).advancePC
    let a9 := write a8 .x0 0
    let a10 := a9.setPC (s.readReg64 .lr)
    have notCarry : (compareFlags count 6).c = false := by
      have fit := count_lt_capacity room
      rw [compare_carry]
      exact decide_eq_false (by simpa [capacity] using Nat.not_le_of_gt fit)
    have branch : effect 2 a2 = a3 := by
      change (if (compareFlags count 6).c then _ else _) = _
      rw [notCarry]
      rfl
    have operand : slotOperand a5 = slotAddr s count := slot_address _ _
    have loadedSlot : HasImage base a6.mem := by
      apply image_transport entry.loaded
      intro i
      apply write32_outside
      intro j
      exact state_code_apart entry (slot_fits room).2 i j
    have loadedCount : HasImage base a8.mem := by
      apply image_transport loadedSlot
      intro i
      apply write64_outside
      intro j
      exact state_code_apart (p := 0) entry (by decide) i j
    have grantSlot : accessGranted a5 instructions[5] := by
      change a5.mem.canWrite (slotOperand a5) 4 = true
      rw [operand]
      exact entry.slotWritable room
    have grantCount : accessGranted a7 instructions[7] := by
      change a6.mem.canWrite (stateAddr s 0) 8 = true
      simpa only [a6, State.advancePC, State.setMem, Memory.canWrite, Memory.write32,
        write8_allPerm] using entry.countWritable room
    have loadReset : effect 3 a3 = a4 := by
      have loaded := entry.resetWord
      change s.mem.read32 (s.readReg64 x1 + 0#64) = reset at loaded
      rw [BitVec.add_zero] at loaded
      change write a3 x1 ((s.mem.read32 (s.readReg64 x1)).setWidth 64) = _
      rw [loaded]
    have storeSlot : effect 5 a5 = a6 := by
      change (a5.setMem (s.mem.write32 (slotOperand a5) ((reset.setWidth 64).setWidth 32))).advancePC = _
      rw [operand, BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.setWidth_eq]
    have pc3 : a3.pc = base + 12#64 := by
      change a2.pc + 4#64 = _
      rw [pc2, BitVec.add_assoc]
      rfl
    have pc4 : a4.pc = base + 16#64 := by
      change a3.pc + 4#64 = _
      rw [pc3, BitVec.add_assoc]
      rfl
    have pc5 : a5.pc = base + 20#64 := by
      change a4.pc + 4#64 = _
      rw [pc4, BitVec.add_assoc]
      rfl
    have pc6 : a6.pc = base + 24#64 := by
      change a5.pc + 4#64 = _
      rw [pc5, BitVec.add_assoc]
      rfl
    have pc7 : a7.pc = base + 28#64 := by
      change a6.pc + 4#64 = _
      rw [pc6, BitVec.add_assoc]
      rfl
    have pc8 : a8.pc = base + 32#64 := by
      change a7.pc + 4#64 = _
      rw [pc7, BitVec.add_assoc]
      rfl
    have pc9 : a9.pc = base + 36#64 := by
      change a8.pc + 4#64 = _
      rw [pc8, BitVec.add_assoc]
      rfl
    have eventSlot : observe a5 instructions[5] = eventAt base s count 5 := by
      change (a5.pc, some (true, slotOperand a5, 4)) = _
      rw [operand]
      congr
    have o2 := observeAt 2 (initial := s) (count := count) (s := a2) (t := a3)
      entry.loaded entry.running pc2 trivial (by
      change (a2.pc, _) = (base + 8#64, _)
      rw [pc2]
      rfl) branch
    have o3 := observeAt 3 (initial := s) (count := count) (s := a3) (t := a4)
      entry.loaded entry.running pc3 entry.resetReadable (by
      change (a3.pc, _) = (base + 12#64, _)
      rw [pc3]
      rfl) loadReset
    have o4 := observeAt 4 (initial := s) (count := count) (s := a4) (t := a5)
      entry.loaded entry.running pc4 trivial (by
      change (a4.pc, _) = (base + 16#64, _)
      rw [pc4]
      rfl) rfl
    have o5 := observeAt 5 (initial := s) (count := count) (s := a5) (t := a6)
      entry.loaded entry.running pc5 grantSlot eventSlot storeSlot
    have o6 := observeAt 6 (initial := s) (count := count) (s := a6) (t := a7)
      loadedSlot entry.running pc6 trivial (by
      change (a6.pc, _) = (base + 24#64, _)
      rw [pc6]
      rfl) rfl
    have o7 := observeAt 7 (initial := s) (count := count) (s := a7) (t := a8)
      loadedSlot entry.running pc7 grantCount (by
      change (a7.pc, _) = (base + 28#64, _)
      rw [pc7]
      rfl) (by change (a7.setMem (a7.mem.write64 (s.readReg64 .x0) (count + 1))).advancePC = _
               simp [a8, stateAddr])
    have o8 := observeAt 8 (initial := s) (count := count) (s := a8) (t := a9)
      loadedCount entry.running pc8 trivial (by
      change (a8.pc, _) = (base + 32#64, _)
      rw [pc8]
      rfl) rfl
    have o9 := observeAt 9 (initial := s) (count := count) (s := a9) (t := a10)
      loadedCount entry.running pc9 trivial (by
      change (a9.pc, _) = (base + 36#64, _)
      rw [pc9]
      rfl) rfl
    have trace : Retires (program base) (callTrace base s count) s a10 := by
      unfold callTrace path
      rw [if_pos room]
      exact .next o0 (.next o1 (.next o2 (.next o3 (.next o4 (.next o5 (.next o6
        (.next o7 (.next o8 (.next o9 (.done _))))))))))
    refine ⟨a10, trace, rfl, rfl, rfl, rfl, rfl, ?_, rfl, ?_⟩
    · simp [referenceMemory, nextCount, room, a10, a9, a8, a7, a6, write, State.writeReg64,
        State.setPC, State.advancePC, State.setMem]
    · intro i keep
      simp only [List.mem_cons, List.mem_singleton, not_or] at keep
      rcases keep with ⟨h0, h1, h2, h3, _⟩
      simp [a10, a9, a8, a7, a6, a5, a4, a3, a2, a1, a0, x1, x2, x3, write,
        State.readReg64, State.writeReg64, RegFile.read, RegFile.write, State.setPC, State.setPState, State.advancePC, State.setMem,
        h0, h1, h2, h3, Ne.symm h0, Ne.symm h1, Ne.symm h2, Ne.symm h3]
  · let a8 := a2.setPC (a2.pc + 24)
    let a9 := write a8 .x0 0
    let a10 := a9.setPC (s.readReg64 .lr)
    have carry : (compareFlags count 6).c = true := by
      rw [compare_carry]
      apply decide_eq_true
      simp only [hasRoom, BitVec.ult, decide_eq_true_eq] at room
      exact Nat.le_of_not_gt room
    have branch : effect 2 a2 = a8 := by
      change (if (compareFlags count 6).c then _ else _) = _
      rw [carry]
      rfl
    have pc8 : a8.pc = base + 32#64 := by
      change a2.pc + 24#64 = _
      rw [pc2, BitVec.add_assoc]
      rfl
    have pc9 : a9.pc = base + 36#64 := by
      change a8.pc + 4#64 = _
      rw [pc8, BitVec.add_assoc]
      rfl
    have o2 := observeAt 2 (initial := s) (count := count) (s := a2) (t := a8)
      entry.loaded entry.running pc2 trivial (by
        change (a2.pc, _) = (base + 8#64, _)
        rw [pc2]
        rfl) branch
    have o8 := observeAt 8 (initial := s) (count := count) (s := a8) (t := a9)
      entry.loaded entry.running pc8 trivial (by
        change (a8.pc, _) = (base + 32#64, _)
        rw [pc8]
        rfl) rfl
    have o9 := observeAt 9 (initial := s) (count := count) (s := a9) (t := a10)
      entry.loaded entry.running pc9 trivial (by
        change (a9.pc, _) = (base + 36#64, _)
        rw [pc9]
        rfl) rfl
    have trace : Retires (program base) (callTrace base s count) s a10 := by
      unfold callTrace path
      rw [if_neg room]
      exact .next o0 (.next o1 (.next o2 (.next o8 (.next o9 (.done _)))))
    refine ⟨a10, trace, rfl, rfl, rfl, rfl, rfl, ?_, rfl, ?_⟩
    · simp [referenceMemory, room, a10, a9, a8, a2, a1, a0, write, State.writeReg64,
        State.setPC, State.setPState, State.advancePC]
    · intro i keep
      simp only [List.mem_cons, List.mem_singleton, not_or] at keep
      rcases keep with ⟨h0, h1, h2, h3, _⟩
      simp [a10, a9, a8, a2, a1, a0, x2, write, State.readReg64, State.writeReg64, RegFile.read, RegFile.write,
        State.setPC, State.setPState, State.advancePC, h0, h2, Ne.symm h0, Ne.symm h2]

end Libp2p.MuxRst.ARM64
