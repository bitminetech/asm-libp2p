import Proofs.ZeroX86_64Guards
import Proofs.CopyX86_64Trace

namespace Libp2p.Zero.X86_64

open X86

def Separated (base address : Val) (size : Nat) : Prop :=
  ∀ i < image.length, ∀ j < size,
    base + BitVec.ofNat 64 i ≠ address + BitVec.ofNat 64 j

set_option maxHeartbeats 650000 in
theorem retainImageWord {base address : Val} {memory : Mem} (value : Val)
    (loaded : ImageLoaded base memory) (separate : Separated base address 8) :
    ImageLoaded base (memory.writeSize .q address value) := by
  apply Eq.trans _ loaded
  unfold memoryImage
  apply List.map_congr_left
  intro i member
  have outside := Libp2p.VarintLength.X86_64.writeN_outside memory address (base + BitVec.ofNat 64 i) value 8
    (separate i (List.mem_range.mp member))
  exact congrArg UInt8.ofBitVec outside

theorem retainImageByte {base address : Val} {memory : Mem} (value : BitVec 8)
    (loaded : ImageLoaded base memory) (separate : Separated base address 1) :
    ImageLoaded base (memory.write address value) := by
  apply Eq.trans _ loaded
  unfold memoryImage
  apply List.map_congr_left
  intro i member
  have outside := separate i (List.mem_range.mp member) 0 (by decide)
  rw [show address + BitVec.ofNat 64 0 = address by simp] at outside
  exact congrArg UInt8.ofBitVec (Mem.read_write_ne _ _ _ _ outside)

theorem jumpBack (s : Cpu) (site : Site) (displacement : Val)
    (instruction : instructions[site.val]! = ⟨.jmp (.rel displacement), 2⟩)
    (running : s.ms = none) (valid : canonical (s.rip + 2#64 + displacement) = true) :
    let t := step instructions[site.val]! s
    t.rip = s.rip + 2#64 + displacement ∧ t.regs = s.regs ∧ t.mem = s.mem ∧ t.ms = none := by
  dsimp only
  rw [instruction]
  simp [step, Cpu.stopped, Op.lockIllegal, running, Cpu.setRipChecked, valid]

theorem wordPass {base : Val} {s : Cpu}
    (image : ImageLoaded base s.mem) (live : s.ms = none)
    (entry : s.rip = sitePC base 12) (enough : 8 ≤ s.regs.r8.toNat)
    (zero : s.regs.rax = 0#64) (jumpTarget : canonical (sitePC base 18) = true)
    (loopTarget : canonical (sitePC base 12) = true)
    (apart : Separated base s.regs.rsi 8) :
    ∃ t, Run base [12, 13, 14, 15, 16, 17] s t ∧ t.rip = sitePC base 12 ∧
      t.ms = none ∧ t.mem = s.mem.writeSize .q s.regs.rsi 0#64 ∧ ImageLoaded base t.mem ∧
      t.regs = { s.regs with rsi := s.regs.rsi + 8#64, r8 := s.regs.r8 - 8#64 } := by
  let tested := step instructions[13]! (step instructions[12]! s)
  let stored := step instructions[14]! tested
  let next := step instructions[15]! stored
  let remaining := step instructions[16]! next
  obtain ⟨front, testPC, testRegs, testMem, testLive⟩ := compareBranch .word image live entry jumpTarget
  change tested.rip = sitePC base (if decide (s.regs.r8.toNat < 8) then 18 else 14) at testPC
  simp only [Nat.not_lt.mpr enough, decide_false, Bool.false_eq_true, if_false] at testPC
  change tested.regs = s.regs at testRegs
  change tested.mem = s.mem at testMem
  have testZero : tested.regs.rax = 0#64 := by
    rw [show tested.regs = s.regs from testRegs, zero]
  have writeStep := single 14 (testMem ▸ image) testLive testPC
  obtain ⟨storedMem, storedRegs, storedPC, storedLive⟩ := storeWord tested testLive testZero
  have changed : stored.mem = s.mem.writeSize .q s.regs.rsi 0#64 := by
    rw [show stored.mem = _ from storedMem, testMem, testRegs]
  have loaded : ImageLoaded base stored.mem := changed.symm ▸ retainImageWord 0#64 image apart
  have nextPC : stored.rip = sitePC base 15 := by
    rw [show stored.rip = _ from storedPC, testPC]
    exact fallThrough base 3 rfl
  have advance := single 15 loaded storedLive nextPC
  obtain ⟨nextRegs, nextMem, nextRIP, nextLive⟩ := advanceWord stored storedLive
  have nextAt : next.rip = sitePC base 16 := by
    rw [show next.rip = _ from nextRIP, nextPC]
    exact fallThrough base 4 rfl
  have reduce := single 16 (nextMem ▸ loaded) nextLive nextAt
  obtain ⟨leftRegs, leftMem, leftPC, leftLive⟩ := recedeWord next nextLive
  have atJump : remaining.rip = sitePC base 17 := by
    rw [show remaining.rip = _ from leftPC, nextAt]
    exact fallThrough base 4 rfl
  have back : remaining.rip + 2#64 + (-19 : Val) = sitePC base 12 := by
    rw [atJump]
    simp only [sitePC, BitVec.add_assoc]
    rfl
  have jump := single 17 (leftMem ▸ nextMem ▸ loaded) leftLive atJump
  obtain ⟨rip, regs, mem, running⟩ := jumpBack remaining 17 (-19 : Val) rfl leftLive (back ▸ loopTarget)
  refine ⟨_, front.trans (writeStep.trans (advance.trans (reduce.trans jump))),
    rip.trans back, running, ?_, ?_, ?_⟩
  · exact mem.trans (leftMem.trans (nextMem.trans changed))
  · rw [mem, leftMem, nextMem]
    exact loaded
  · rw [regs, leftRegs, nextRegs, storedRegs, testRegs]
    rfl

theorem bytePass {base : Val} {s : Cpu}
    (image : ImageLoaded base s.mem) (live : s.ms = none)
    (entry : s.rip = sitePC base 18) (enough : 1 ≤ s.regs.r8.toNat)
    (zero : s.regs.rax = 0#64) (jumpTarget : canonical (sitePC base 24) = true)
    (loopTarget : canonical (sitePC base 18) = true)
    (apart : Separated base s.regs.rsi 1) :
    ∃ t, Run base [18, 19, 20, 21, 22, 23] s t ∧ t.rip = sitePC base 18 ∧
      t.ms = none ∧ t.mem = s.mem.write s.regs.rsi 0#8 ∧ ImageLoaded base t.mem ∧
      t.regs = { s.regs with rsi := s.regs.rsi + 1#64, r8 := s.regs.r8 - 1#64 } := by
  let tested := step instructions[19]! (step instructions[18]! s)
  let stored := step instructions[20]! tested
  let next := step instructions[21]! stored
  let remaining := step instructions[22]! next
  obtain ⟨front, testPC, testRegs, testMem, testLive⟩ := byteBranch image live entry jumpTarget
  have nonzero : s.regs.r8 ≠ 0#64 := by
    intro h
    rw [h] at enough
    exact (by decide : ¬1 ≤ (0#64).toNat) enough
  simp only [if_neg nonzero] at testPC
  change tested.regs = s.regs at testRegs
  change tested.mem = s.mem at testMem
  have testZero : tested.regs.rax = 0#64 := by
    rw [show tested.regs = s.regs from testRegs, zero]
  have writeStep := single 20 (testMem ▸ image) testLive testPC
  obtain ⟨storedMem, storedRegs, storedPC, storedLive⟩ := storeByte tested testLive testZero
  have changed : stored.mem = s.mem.write s.regs.rsi 0#8 := by
    rw [show stored.mem = _ from storedMem, testMem, testRegs]
  have loaded : ImageLoaded base stored.mem := changed.symm ▸ retainImageByte 0#8 image apart
  have nextPC : stored.rip = sitePC base 21 := by
    rw [show stored.rip = _ from storedPC, testPC]
    exact fallThrough base 2 rfl
  have advance := single 21 loaded storedLive nextPC
  obtain ⟨nextRegs, nextMem, nextRIP, nextLive⟩ := advanceByte stored storedLive
  have nextAt : next.rip = sitePC base 22 := by
    rw [show next.rip = _ from nextRIP, nextPC]
    exact fallThrough base 3 rfl
  have reduce := single 22 (nextMem ▸ loaded) nextLive nextAt
  obtain ⟨leftRegs, leftMem, leftPC, leftLive⟩ := recedeByte next nextLive
  have atJump : remaining.rip = sitePC base 23 := by
    rw [show remaining.rip = _ from leftPC, nextAt]
    exact fallThrough base 3 rfl
  have back : remaining.rip + 2#64 + (-15 : Val) = sitePC base 18 := by
    rw [atJump]
    simp only [sitePC, BitVec.add_assoc]
    rfl
  have jump := single 23 (leftMem ▸ nextMem ▸ loaded) leftLive atJump
  obtain ⟨rip, regs, mem, running⟩ := jumpBack remaining 23 (-15 : Val) rfl leftLive (back ▸ loopTarget)
  refine ⟨_, front.trans (writeStep.trans (advance.trans (reduce.trans jump))),
    rip.trans back, running, ?_, ?_, ?_⟩
  · exact mem.trans (leftMem.trans (nextMem.trans changed))
  · rw [mem, leftMem, nextMem]
    exact loaded
  · rw [regs, leftRegs, nextRegs, storedRegs, testRegs]
    rfl

end Libp2p.Zero.X86_64
