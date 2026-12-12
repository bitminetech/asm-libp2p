import Proofs.PartialFlagsX86_64Path
import Proofs.VarintLengthX86_64Concurrency

namespace Libp2p.PartialFlags.X86_64
open X86
open Libp2p.SeenDelivered.X86_64 (load cmp branch zero)
open Libp2p.VarintPut.X86_64 (Region Observation)
open Libp2p.VarintLength.X86_64 (writeN_outside)
set_option linter.unusedSimpArgs false

theorem Located.firstReturn {rights : Rights} {base stop : Val} {s : Cpu} {path : List Nat}
    (ready : Located rights base s path) (finishes : (roll s path).rip = stop)
    (outside : ∀ i ∈ offsets, base + BitVec.ofNat 64 i ≠ stop) :
    FirstReturn rights base stop s (eventPath s path) (roll s path) := by
  induction path generalizing s with
  | nil => exact .done s finishes
  | cons i rest ih =>
    obtain ⟨bound, pc, permits, loaded, live, executable, next⟩ := ready
    have bound20 : i < 20 := bound
    have offset : offsets[i]! ∈ offsets := by rw [getElem!_pos offsets i bound]; exact List.getElem_mem bound
    have hit := fetch_site base s i bound loaded (by simpa only [getElem!_pos offsets i bound] using pc)
    have before : s.rip ≠ stop := pc ▸ outside _ offset
    exact .next ⟨i, bound20⟩ before live hit permits executable
      (by change FirstReturn rights base stop (step instructions[i]! s) _ _
          rw [getElem!_pos instructions i (show i < instructions.length from bound20)]
          have effect : step instructions[i] s = stepEffect s i := instruction_effect ⟨i, bound20⟩ s live
          exact effect.symm ▸ ih next finishes)

private theorem preservedStep (s : Cpu) (i : Nat) (bound : i < 20) :
    Preserved s (stepEffect s i) := by
  have casesOf : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 := by omega
  rcases casesOf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp [Preserved, stepEffect, load, cmp, branch, zero, add, test, shr, mask,
      ShellSize.X86_64.multiplied, Cpu.setRipChecked, Cpu.setRip,
      Cpu.setFlags, Cpu.setReg, Cpu.undefBit, Regs.set, Cpu.halt]
  all_goals (try split) <;> (try split) <;> (try cases h : s.ms) <;> simp_all

theorem Preserved.trans {a b c : Cpu} (ab : Preserved a b) (bc : Preserved b c) : Preserved a c := by
  obtain ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11⟩ := ab
  obtain ⟨b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11⟩ := bc
  exact ⟨b1.trans a1,b2.trans a2,b3.trans a3,b4.trans a4,b5.trans a5,b6.trans a6,b7.trans a7,
    b8.trans a8,b9.trans a9,b10.trans a10,b11.trans a11⟩

theorem Located.preserved {rights : Rights} {base : Val} {s : Cpu} {path : List Nat}
    (ready : Located rights base s path) : Preserved s (roll s path) := by
  induction path generalizing s with
  | nil => simp [roll, Preserved]
  | cons i rest ih =>
    obtain ⟨bound, _, _, _, _, _, tail⟩ := ready
    exact (preservedStep s i bound).trans (ih tail)

theorem patchOutside (m : Mem) (p value a : Val) (apart : ¬Region p 8 a) :
    (m.writeSize .q p value).read a = m.read a :=
  writeN_outside _ _ _ _ _ (fun i hi eq => apart ⟨i, hi, eq⟩)

private theorem resultCode {rights : Rights} {base : Val} {s : Cpu}
    {bytes : Nat}
    (entry : Boundary rights base s bytes) (v : Val) :
    ImageLoaded base (s.mem.writeSize .q s.regs.rdx v) := by
  unfold ImageLoaded
  rw [← entry.codeImage]
  unfold memoryImage
  apply List.map_congr_left
  intro i inside
  rw [patchOutside]
  intro overlaps
  exact (entry.outputSeparate _ overlaps).1 ⟨i, List.mem_range.mp inside, rfl⟩

private theorem resultReturn {rights : Rights} {base : Val} {s : Cpu}
    {bytes : Nat}
    (entry : Boundary rights base s bytes) (v : Val) :
    (s.mem.writeSize .q s.regs.rdx v).readSize .q s.regs.rsp = s.mem.readSize .q s.regs.rsp := by
  apply Mem.readN_congr _ _ _ 8
  intro i hi
  exact patchOutside _ _ _ _ (fun overlaps => (entry.outputSeparate _ overlaps).2.2.2 ⟨i, hi, rfl⟩)

private theorem capAddr (s : Cpu) :
    s.regs.rdi + (s.mem.readSize .q s.regs.rsi * 184#64 +
      s.mem.readSize .q (s.regs.rdi + 1328#64) + 72#64) = (input s).capabilityAddress := by
  rw [capability_scalar]
  simp [input, Input.peer, Input.peerTable, peerQueryOffset, statePeerTableOffset, offset, BitVec.add_assoc,
    BitVec.add_comm (s.mem.readSize .q s.regs.rsi * 184#64)]

private theorem subAddr (s : Cpu) :
    s.regs.rdi +
      ((s.mem.readSize .q s.regs.rsi * s.mem.readSize .q (s.regs.rdi + 1352#64) +
        s.mem.readSize .q (s.regs.rsi + 8#64)) * 64#64 +
        s.mem.readSize .q (s.regs.rdi + 1360#64)) = (input s).subscriptionAddress := by
  rw [subscription_scalar]
  simp [input, Input.peer, Input.topic, Input.topicCount, Input.subscriptionTable, offset,
    peerQueryOffset, topicQueryOffset, stateTopicCountOffset, stateSubscriptionTableOffset,
    BitVec.add_assoc, BitVec.add_comm ((s.mem.readSize .q s.regs.rsi * s.mem.readSize .q
      (s.regs.rdi + 1352#64) + s.mem.readSize .q (s.regs.rsi + 8#64)) * 64#64)]

private def Outcome (rights : Rights) (base : Val) (s : Cpu) : Prop :=
  let p := path (input s)
  let f := sliceRoll (slice s) p
  sliceLocated rights base (slice s) p ∧
    sliceEvents (slice s) p = trace base s.regs.rsp (input s) ∧
    f.memory = s.mem.writeSize .q s.regs.rdx (input s).result ∧
    f.pc = s.mem.readSize .q s.regs.rsp ∧
    f.slot = 0#64 ∧ f.stack = s.regs.rsp + 8#64 ∧ f.status = none

private theorem outcome (rights : Rights) (base : Val) (s : Cpu) (bytes : Nat)
    (entry : Boundary rights base s bytes) : Outcome rights base s := by
  have pc := entry.entry
  have live := entry.live
  have code := entry.codeImage
  have branch76 := entry.branches.missing
  have branch78 := entry.branches.finish
  have canonical := entry.canonicalRet
  have readConfig := entry.readConfig
  have readReturn := entry.readReturn
  have writeResult := entry.writeResult
  have returned := resultReturn entry (input s).result
  have postCode := resultCode entry (input s).result
  have capAddress := capAddr s
  have subAddress := subAddr s
  simp only [BitVec.add_assoc, input] at capAddress subAddress
  simp only [input, offset, stateConfigOffset] at readConfig writeResult
  unfold Outcome
  by_cases disabled : (input s).enabled = 0#64
  · have cfg : s.mem.readSize .q (s.regs.rdi + 1216#64) = 0#64 := disabled
    have zero : (input s).result = 0#64 := by simp [Input.result, value, disabled]
    rw [zero] at returned postCode
    simp only [path, if_pos disabled, trace, zero]
    simp [sliceLocated, sliceEvents, sliceRoll, slicePermits, sliceEvent, sliceRead,
      path, disabled, projected, op, slice, checkedPC, multiplySlice, pc, offsets, offset, input,
      stateConfigOffset, BitVec.add_assoc, cfg, code, live, branch76, branch78, returned, canonical,
      readConfig, readReturn, writeResult, postCode]
  · have cfg : s.mem.readSize .q (s.regs.rdi + 1216#64) ≠ 0#64 := disabled
    have rp := entry.readPeer disabled
    have rpt := entry.readPeerTable disabled
    have rc := entry.readCapability disabled
    simp only [input, offset, statePeerTableOffset] at rp rpt rc
    cases support : negotiated (input s).capability
    · have noCap : s.mem.readSize .q (input s).capabilityAddress &&& 64#64 = 0#64 :=
        (negotiated_mask _).mp support
      simp only [input] at noCap
      have zero : (input s).result = 0#64 := by simp [Input.result, value, support]
      rw [zero] at returned postCode
      simp only [path, if_neg disabled, trace, support, Bool.false_eq_true, if_false, zero]
      simp [sliceLocated, sliceEvents, sliceRoll, slicePermits, sliceEvent, sliceRead,
        path, disabled, support, projected, op, slice, checkedPC, multiplySlice, pc, offsets, offset,
        input, stateConfigOffset, statePeerTableOffset, BitVec.add_assoc, cfg, code, live,
        branch76, branch78, returned, canonical, readConfig, readReturn, writeResult, postCode,
        rp, rpt, rc, capAddress, noCap]
    · have yesCap : s.mem.readSize .q (input s).capabilityAddress &&& 64#64 ≠ 0#64 := by
        intro zero
        have impossible := (negotiated_mask (input s).capability).mpr zero
        simp [support] at impossible
      simp only [input] at yesCap
      have rt := entry.readTopic disabled support
      have rtc := entry.readTopicCount disabled support
      have rst := entry.readSubscriptionTable disabled support
      have rs := entry.readSubscription disabled support
      simp only [input, offset, topicQueryOffset, stateTopicCountOffset, stateSubscriptionTableOffset] at rt rtc rst rs
      let w := s.mem.readSize .q (input s).subscriptionAddress
      have result : (input s).result = (w >>> (3 : Nat)) &&& 3#64 := by
        unfold Input.result value
        rw [if_pos ⟨disabled, support⟩, subscription_mask]
        rfl
      rw [result] at returned postCode
      simp only [input, w] at returned postCode
      simp only [path, if_neg disabled, trace, support, if_true, result]
      simp [sliceLocated, sliceEvents, sliceRoll, slicePermits, sliceEvent, sliceRead,
        path, disabled, support, projected, op, slice, checkedPC, multiplySlice, pc, offsets, offset,
        input, stateConfigOffset, statePeerTableOffset, topicQueryOffset, stateTopicCountOffset,
        stateSubscriptionTableOffset, BitVec.add_assoc, cfg, code, live, branch76, branch78,
        returned, canonical, readConfig, readReturn, writeResult, postCode, rp, rpt, rc, capAddress,
        yesCap, rt, rtc, rst, rs, subAddress, w]

theorem referenceExecution (rights : Rights) (base : Val) (s : Cpu) (bytes : Nat)
    (entry : Boundary rights base s bytes) :
    let p := path (input s)
    let f := roll s p
    Located rights base s p ∧ eventPath s p = trace base s.regs.rsp (input s) ∧
      f.mem = s.mem.writeSize .q s.regs.rdx (input s).result ∧
      f.rip = s.mem.readSize .q s.regs.rsp ∧ f.regs.rax = 0#64 ∧
      f.regs.rsp = s.regs.rsp + 8#64 ∧ f.ms = none := by
  obtain ⟨left, observation, mem, pc, value, stack, status⟩ := outcome rights base s bytes entry
  have bound := bounded_sites (input s)
  have same := slice_roll s (path (input s)) bound
  have resultMem := (congrArg Slice.memory same).trans mem
  have resultPC := (congrArg Slice.pc same).trans pc
  have resultValue := (congrArg Slice.slot same).trans value
  have resultStack := (congrArg Slice.stack same).trans stack
  have resultStatus := (congrArg Slice.status same).trans status
  exact ⟨slice_located left entry.code, (slice_events s _ bound).trans observation,
    resultMem, resultPC, resultValue, resultStack, resultStatus⟩

end Libp2p.PartialFlags.X86_64
