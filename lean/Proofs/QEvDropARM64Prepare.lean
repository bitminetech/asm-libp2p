import Proofs.QEvDropARM64Setup
import Proofs.QEvDropARM64ScanTrace

namespace Libp2p.QEvDrop.ARM64

open Arm64
open MplexHeader (Span Disjoint subspan)
open MplexHeader.ARM64.Memory (Agree write64_canRead)

set_option linter.unusedSimpArgs false

structure AtPrepare (base : Addr) (original scanned : State) (records : Events) (accepted : Nat) : Prop where
  position : scanned.pc = site base 13
  running : scanned.status = .Running
  memory : scanned.mem = savedMemory original
  stack : scanned.sp = frame original
  list : scanned.readReg64 .x0 = stateAddress original
  bytes : scanned.readReg64 .x4 = BitVec.ofNat 64 (byteCount records)
  skipped : scanned.readReg64 .x3 = BitVec.ofNat 64 (removed records accepted)

def jobWords (records : Events) (accepted : Nat) : List Addr :=
  let job := wordJob records accepted
  [job.mode, job.sourceExtent, job.stateExtent, job.sourceOffset, job.destinationOffset, job.count]

def writeJob (s : State) (words : List Addr) (m : Memory) : Memory :=
  (words.zipIdx).foldl (fun current (value, index) =>
    current.write64 (slot s (16 + 8 * index)) value) m

def updatedCount (original : State) (records : Events) (accepted : Nat) : Memory :=
  (savedMemory original).write64 (countAddress original) (BitVec.ofNat 64 (retainedCount records accepted))

def preparedMemory (original : State) (records : Events) (accepted : Nat) : Memory :=
  writeJob original (jobWords records accepted) (updatedCount original records accepted)

def prepareState (base : Addr) (original scanned : State) (records : Events)
    (accepted index : Nat) : State :=
  if index ≤ 13 then scanned else
  let job := wordJob records accepted
  let p := scanned.writeReg64 .x4 job.count
  let p := if index ≥ 16 then p.writeReg64 .x3 job.sourceOffset else p
  let p := if index ≥ 17 then p.writeReg64 .x2 (stateAddress original) else p
  let p := if index ≥ 18 then p.writeReg64 .x6
    (if index ≤ 19 then 1 else if index = 20 ∨ 25 ≤ index then 24 else job.stateExtent) else p
  let p := if index ≥ 27 then p.writeReg64 .x0 (slot original 16) else p
  let p := if index ≥ 28 then p.writeReg64 .x1 (slot original 64) else p
  let p := if index ≥ 29 then p.writeReg64 .lr (resume base) else p
  let saved := if index ≥ 15 then updatedCount original records accepted else savedMemory original
  let written := if index ≥ 26 then 6 else if index ≥ 24 then 4 else if index ≥ 19 then 2 else 0
  let memory := writeJob original ((jobWords records accepted).take written) saved
  (p.setMem memory).setPC (if index ≥ 29 then callee base else site base index)

theorem stack_slot_nat (s : State) (offset : Nat) (within : offset < 80)
    (extent : 80 ≤ s.sp.toNat) :
    (slot s offset).toNat = s.sp.toNat - 80 + offset := by
  have frameNat : (frame s).toNat = s.sp.toNat - 80 := by
    exact BitVec.toNat_sub_of_le (show 80#64 ≤ s.sp from extent)
  have limit := s.sp.isLt
  have under : offset < 2^64 := by omega
  unfold slot
  rw [BitVec.toNat_add, frameNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt under, Nat.mod_eq_of_lt (by omega)]

private theorem slot_disjoint (s : State) (left right : Nat)
    (leftFit : left + 8 ≤ 80) (rightFit : right + 8 ≤ 80)
    (apart : left + 8 ≤ right ∨ right + 8 ≤ left) :
    Disjoint (slot s left) 8 (slot s right) 8 := by
  rintro p ⟨a, aBound, aEq⟩ ⟨b, bBound, bEq⟩
  have sameAddress : frame s + BitVec.ofNat 64 (left + a) =
      frame s + BitVec.ofNat 64 (right + b) := by
    simpa only [slot, BitVec.ofNat_add, BitVec.add_assoc] using aEq.symm.trans bEq
  have indexes := congrArg BitVec.toNat ((BitVec.add_right_inj (frame s)).mp sameAddress)
  have leftSmall : left + a < 2^64 := by omega
  have rightSmall : right + b < 2^64 := by omega
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt leftSmall, Nat.mod_eq_of_lt rightSmall] at indexes
  omega

theorem prepare_grants (original : State) (records : Events) (accepted n : Nat) (afterCount : Bool)
    (address : Addr) (size : Nat) :
    let m := if afterCount then updatedCount original records accepted else savedMemory original
    let out := writeJob original ((jobWords records accepted).take n) m
    (original.mem.canRead address size = true → out.canRead address size = true) ∧
      out.canWrite address size = original.mem.canWrite address size := by
  have stepWrite (m : Memory) (p value : Addr) :
      (m.write64 p value).canWrite address size = m.canWrite address size := by
    simp only [Memory.write64, Memory.canWrite, VarintLength.ARM64.write8_allPerm]
  have each (words : List (Addr × Nat)) (m : Memory) :
      let out := words.foldl (fun current (value, index) =>
        current.write64 (slot original (16 + 8 * index)) value) m
      (m.canRead address size = true → out.canRead address size = true) ∧
      out.canWrite address size = m.canWrite address size := by
    induction words generalizing m with
    | nil => exact ⟨fun h => h, rfl⟩
    | cons word rest ih =>
      obtain ⟨value, index⟩ := word
      obtain ⟨reads, writes⟩ := ih (m.write64 (slot original (16 + 8 * index)) value)
      exact ⟨fun yes => reads (write64_canRead _ _ _ _ _ yes),
        writes.trans (stepWrite _ _ _)⟩
  have baseRead (yes : original.mem.canRead address size = true) :
      (savedMemory original).canRead address size = true := by
    unfold savedMemory
    exact write64_canRead _ _ _ _ _ (write64_canRead _ _ _ _ _ yes)
  have baseWrite : (savedMemory original).canWrite address size =
      original.mem.canWrite address size := by
    unfold savedMemory
    rw [stepWrite, stepWrite]
  cases afterCount
  · obtain ⟨reads, writes⟩ := each (((jobWords records accepted).take n).zipIdx) (savedMemory original)
    exact ⟨fun yes => reads (baseRead yes), writes.trans baseWrite⟩
  · obtain ⟨reads, writes⟩ :=
      each (((jobWords records accepted).take n).zipIdx) (updatedCount original records accepted)
    refine ⟨fun yes => reads (write64_canRead _ _ _ _ _ (baseRead yes)), writes.trans ?_⟩
    unfold updatedCount
    rw [stepWrite, baseWrite]

private theorem stack_write_agree (original : State) (m : Memory) (offset : Nat)
    (value : Addr) (width : offset + 8 ≤ 80) {address : Addr} {size : Nat}
    (apart : Disjoint address size (frame original) 80) :
    Agree (m.write64 (slot original offset) value) m address size := by
  apply Agree.write64 (fun _ _ => rfl)
  intro p target inSlot
  exact apart p target (subspan width inSlot)

private theorem count_write_agree (original : State) (m : Memory) (value : Addr)
    {address : Addr} {size : Nat}
    (apart : Disjoint address size (stateAddress original) (partOffset + capacity)) :
    Agree (m.write64 (countAddress original) value) m address size := by
  apply Agree.write64 (fun _ _ => rfl)
  intro p target inCount
  exact apart p target (subspan (offset := 16) (size := 8) (by decide) inCount)

theorem prepare_agree (original : State) (records : Events) (accepted n : Nat)
    (written : n = 0 ∨ n = 2 ∨ n = 4 ∨ n = 6) (afterCount : Bool)
    {address : Addr} {size : Nat}
    (stackApart : Disjoint address size (frame original) 80)
    (stateApart : Disjoint address size (stateAddress original) (partOffset + capacity)) :
    let initial := if afterCount then updatedCount original records accepted else savedMemory original
    Agree (writeJob original ((jobWords records accepted).take n) initial) original.mem address size := by
  let initial := if afterCount then updatedCount original records accepted else savedMemory original
  have saved : Agree (savedMemory original) original.mem address size :=
    (stack_write_agree original _ 8 _ (by decide) stackApart).trans
      (stack_write_agree original _ 0 _ (by decide) stackApart)
  have previous : Agree initial original.mem address size := by
    cases afterCount
    · exact saved
    · exact (count_write_agree original _ _ stateApart).trans saved
  have slots : Agree (writeJob original ((jobWords records accepted).take n) initial)
      initial address size := by
    rcases written with rfl | rfl | rfl | rfl
    · exact fun _ _ => rfl
    · exact (stack_write_agree original _ 24 _ (by decide) stackApart).trans
        (stack_write_agree original _ 16 _ (by decide) stackApart)
    · exact (stack_write_agree original _ 40 _ (by decide) stackApart).trans
        ((stack_write_agree original _ 32 _ (by decide) stackApart).trans
          ((stack_write_agree original _ 24 _ (by decide) stackApart).trans
            (stack_write_agree original _ 16 _ (by decide) stackApart)))
    · exact (stack_write_agree original _ 56 _ (by decide) stackApart).trans
        ((stack_write_agree original _ 48 _ (by decide) stackApart).trans
          ((stack_write_agree original _ 40 _ (by decide) stackApart).trans
            ((stack_write_agree original _ 32 _ (by decide) stackApart).trans
              ((stack_write_agree original _ 24 _ (by decide) stackApart).trans
                (stack_write_agree original _ 16 _ (by decide) stackApart)))))
  exact slots.trans previous

private theorem prepare_wrapper {base original scanned records accepted}
    (e : Entry base original records accepted) (p : AtPrepare base original scanned records accepted)
    (index : Nat) :
    HasImage base (prepareState base original scanned records accepted index).mem := by
  have image (n : Nat) (written : n = 0 ∨ n = 2 ∨ n = 4 ∨ n = 6) (afterCount : Bool) :
      let initial := if afterCount then updatedCount original records accepted else savedMemory original
      HasImage base (writeJob original ((jobWords records accepted).take n) initial) := by
    intro initial i
    obtain ⟨aligned, executable, word⟩ := e.wrapper i
    have keeps := (prepare_agree original records accepted n written afterCount e.wrapperFrame
      (fun a hb hs => e.stateWrapper a hs hb)).subspan
      (offset := 4 * i.val) (size := 4) (by have := i.isLt; omega)
    exact ⟨aligned, keeps.canExec.trans executable, keeps.read32.trans word⟩
  unfold prepareState
  split
  · rw [p.memory]
    simpa [writeJob] using image 0 (by simp) false
  · let first := decide (15 ≤ index)
    change HasImage base (writeJob original _ (if 15 ≤ index then _ else _))
    have cond : (if decide (15 ≤ index) then updatedCount original records accepted
        else savedMemory original) =
        (if 15 ≤ index then updatedCount original records accepted else savedMemory original) := by simp
    rw [← cond]
    split
    · exact image 6 (by simp) first
    · split
      · exact image 4 (by simp) first
      · split
        · exact image 2 (by simp) first
        · exact image 0 (by simp) first

private theorem retained_word (records : Events) (accepted : Nat) :
    BitVec.ofNat 64 (byteCount records) - BitVec.ofNat 64 (removed records accepted) =
      BitVec.ofNat 64 (retainedCount records accepted) := by
  have counts := count_conservation records accepted
  conv in BitVec.ofNat 64 (byteCount records) => rw [← counts, BitVec.ofNat_add]
  rw [BitVec.add_comm, BitVec.add_sub_cancel]
  rfl

private theorem word_shift (records : Events) (accepted : Nat) :
    BitVec.ofNat 64 (removed records accepted) + 24#64 =
      (wordJob records accepted).sourceOffset := by
  simp [wordJob, copyJob, partOffset, BitVec.ofNat_add, BitVec.add_comm]

private theorem prepare_site {base original scanned records accepted}
    (p : AtPrepare base original scanned records accepted) {index : Nat}
    (lower : 13 ≤ index) (upper : index < 29) :
    (prepareState base original scanned records accepted index).pc = site base index := by
  by_cases h : index ≤ 13
  · have eq : index = 13 := by omega
    subst index
    simpa [prepareState] using p.position
  · simp [prepareState, h, Nat.not_le.mpr upper, State.setPC]

private theorem prepare_live {base original scanned records accepted}
    (p : AtPrepare base original scanned records accepted) (index : Nat) :
    (prepareState base original scanned records accepted index).status = .Running := by
  have write (t : State) (r : Reg) (v : Addr) :
      (t.writeReg64 r v).status = t.status := by cases r <;> rfl
  have choose (c : Prop) [Decidable c] (a b : State) :
      (if c then a else b).status = (if c then a.status else b.status) := by
    split <;> rfl
  have update (t : State) (m : Memory) (pc : Addr) :
      ((t.setMem m).setPC pc).status = t.status := rfl
  simp only [prepareState, choose, update, write, ite_self, p.running]

theorem prepare_subtract {base original scanned records accepted}
    (e : Entry base original records accepted) (p : AtPrepare base original scanned records accepted) :
    Step base scanned (prepareState base original scanned records accepted 14) (site base 13, []) := by
  have image : HasImage base scanned.mem := by
    simpa [prepareState] using prepare_wrapper e p 13
  apply wrapper_step 13 image p.running p.position
  · change granted scanned instructions[13]!
    simp [granted, observed, instructions]
  · change (scanned.writeReg64 .x4
      (AddWithCarry64 (scanned.readReg64 .x4) (~~~(scanned.readReg64 .x3 <<< (0 : Nat))) true).1).advancePC = _
    have subtract (x y : Addr) : (AddWithCarry64 x (~~~y) true).1 = x - y := by
      change (1#65 + ((~~~y).setWidth 65 + x.setWidth 65)).setWidth 64 = _
      rw [BitVec.setWidth_add _ _ (by decide), BitVec.setWidth_add _ _ (by decide)]
      simp only [BitVec.setWidth_setWidth_of_le _ (by decide : 64 ≤ 65)]
      rw [BitVec.setWidth_not (by decide), BitVec.setWidth_eq, BitVec.sub_eq_add_neg, BitVec.neg_eq_not_add]
      ac_rfl
    rw [BitVec.shiftLeft_zero, subtract, p.bytes, p.skipped, retained_word]
    simp [prepareState, writeJob, jobWords, wordJob, copyJob, retainedCount,
      State.advancePC, State.setPC, State.setMem, p.memory, p.position, site, BitVec.add_assoc]
  · change (scanned.pc, []) = _
    rw [p.position]

theorem prepare_store_count {base original scanned records accepted}
    (e : Entry base original records accepted) (p : AtPrepare base original scanned records accepted) :
    Step base (prepareState base original scanned records accepted 14)
      (prepareState base original scanned records accepted 15)
      (site base 14, [⟨countAddress original, 8, true⟩]) := by
  let before := prepareState base original scanned records accepted 14
  have pos : before.pc = site base 14 := prepare_site p (index := 14) (by decide) (by decide)
  have list : before.readReg64 .x0 = stateAddress original := by
    simpa [before, prepareState, State.readReg64, State.writeReg64, State.setMem, State.setPC,
      RegFile.read, RegFile.write, Reg.x0, Reg.x4] using p.list
  have count : before.readReg64 .x4 = BitVec.ofNat 64 (retainedCount records accepted) := by
    simp [before, prepareState, State.readReg64, State.writeReg64, State.setMem, State.setPC,
      RegFile.read, RegFile.write, Reg.x4, wordJob, copyJob, retainedCount]
  have memory : before.mem = savedMemory original := rfl
  have writable : before.mem.canWrite (countAddress original) 8 = true := by
    rw [memory]
    exact (prepare_grants original records accepted 0 false (countAddress original) 8).2.trans
      e.countWritable
  have observation : observed before instructions[14]! =
      (site base 14, [⟨countAddress original, 8, true⟩]) := by
    simp only [observed, show instructions[14]! = .str .X64 .x4 (.Offset .x0 16) from rfl,
      evalAddrMode, pos, list, countAddress, MemWidth.bytes]
  apply wrapper_step 14 (prepare_wrapper e p 14) (prepare_live p 14) pos
  · change granted before instructions[14]!
    refine ⟨?_, ?_⟩
    · intro access member
      rw [observation] at member
      simp only [List.mem_singleton] at member
      subst access
      exact writable
    · intro usesSP
      contradiction
  · change (program base).evalInst instructions[14]! before = _
    simp only [show instructions[14]! = .str .X64 .x4 (.Offset .x0 16) from rfl,
      Program.evalInst, execInstWithSvc, execStr, checkAddrSPAligned, AddrMode.baseReg,
      checkRegSPAligned, evalAddrMode, State.readReg, list, count, Memory.writeSized, countAddress]
    rw [← countAddress, writable]
    simp [before, prepareState, writeJob, State.advancePC, State.setPC, State.setMem, site,
      updatedCount, wordJob, copyJob, retainedCount, BitVec.add_assoc]
  · exact observation

theorem prepare_registers {base original scanned records accepted}
    (e : Entry base original records accepted) (p : AtPrepare base original scanned records accepted) :
    ∀ i : Fin 3, Step base (prepareState base original scanned records accepted (i.val + 15))
      (prepareState base original scanned records accepted (i.val + 16)) (site base (i.val + 15), []) := by
  intro ⟨i, bound⟩
  let atIndex := prepareState base original scanned records accepted
  have each : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  have position (n : Nat) (lo : 13 ≤ n) (hi : n < 29) : (atIndex n).pc = site base n :=
    prepare_site p lo hi
  rcases each with rfl | rfl | rfl
  · apply wrapper_step 15 (prepare_wrapper e p 15) (prepare_live p 15) (position 15 (by decide) (by decide))
    · change granted (atIndex 15) instructions[15]!
      simp [granted, observed, instructions]
    · change ((atIndex 15).writeReg64 .x3
        (AddWithCarry64 ((atIndex 15).readReg64 .x3) 24 false).1).advancePC = atIndex 16
      have skipped : (atIndex 15).readReg64 .x3 = BitVec.ofNat 64 (removed records accepted) := by
        simpa [atIndex, prepareState, State.readReg64, State.writeReg64, State.setMem,
          State.setPC, RegFile.read, RegFile.write, Reg.x3, Reg.x4] using p.skipped
      rw [skipped]
      have plus (x : Addr) : (AddWithCarry64 x 24 false).1 = x + 24 := by
        simp [AddWithCarry64, BitVec.setWidth_add, BitVec.add_comm]
      rw [plus]
      have sourceOffset : BitVec.ofNat 64 (removed records accepted) + 24 =
          (wordJob records accepted).sourceOffset := word_shift records accepted
      rw [sourceOffset]
      simp [atIndex, prepareState, State.writeReg64, State.advancePC, State.setMem, State.setPC,
        RegFile.write, Reg.x3, site, BitVec.add_assoc]
    · change ((atIndex 15).pc, []) = _
      rw [position 15 (by decide) (by decide)]
  · apply wrapper_step 16 (prepare_wrapper e p 16) (prepare_live p 16) (position 16 (by decide) (by decide))
    · change granted (atIndex 16) instructions[16]!
      simp [granted, observed, instructions]
    · change ((atIndex 16).writeReg64 .x2 (0 ||| ((atIndex 16).readReg64 .x0 <<< (0 : Nat)))).advancePC =
        atIndex 17
      have list : (atIndex 16).readReg64 .x0 = stateAddress original := by
        simpa [atIndex, prepareState, State.readReg64, State.writeReg64, State.setMem, State.setPC,
          RegFile.read, RegFile.write, Reg.x0, Reg.x3, Reg.x4] using p.list
      rw [list]
      simp [atIndex, prepareState, State.writeReg64, State.advancePC, State.setMem, State.setPC,
        RegFile.write, Reg.x2, site, BitVec.add_assoc]
    · change ((atIndex 16).pc, []) = _
      rw [position 16 (by decide) (by decide)]
  · apply wrapper_step 17 (prepare_wrapper e p 17) (prepare_live p 17) (position 17 (by decide) (by decide))
    · change granted (atIndex 17) instructions[17]!
      simp [granted, observed, instructions]
    · change ((atIndex 17).writeReg64 .x6 1).advancePC = atIndex 18
      simp [atIndex, prepareState, State.writeReg64, State.advancePC, State.setMem, State.setPC,
        RegFile.write, Reg.x6, site, BitVec.add_assoc]
    · change ((atIndex 17).pc, []) = _
      rw [position 17 (by decide) (by decide)]

theorem prepare_literals {base original scanned records accepted}
    (e : Entry base original records accepted) (p : AtPrepare base original scanned records accepted)
    (index : Nat) (literal : index = 19 ∨ index = 20 ∨ index = 21 ∨ index = 22 ∨ index = 24) :
    Step base (prepareState base original scanned records accepted index)
      (prepareState base original scanned records accepted (index + 1)) (site base index, []) := by
  let atIndex := prepareState base original scanned records accepted
  have position (n : Nat) (lo : 13 ≤ n) (hi : n < 29) : (atIndex n).pc = site base n :=
    prepare_site p lo hi
  rcases literal with rfl | rfl | rfl | rfl | rfl
  · apply wrapper_step 19 (prepare_wrapper e p 19) (prepare_live p 19) (position 19 (by decide) (by decide))
    · change granted (atIndex 19) instructions[19]!
      simp [granted, observed, instructions]
    · change ((atIndex 19).writeReg64 .x6 24).advancePC = atIndex 20
      simp [atIndex, prepareState, State.writeReg64, State.advancePC, State.setMem, State.setPC,
        RegFile.write, Reg.x6, wordJob, copyJob, partOffset, capacity, site, BitVec.add_assoc]
      funext i
      by_cases same : i = 6#5 <;> simp [same]
    · change ((atIndex 19).pc, []) = _
      rw [position 19 (by decide) (by decide)]
  · apply wrapper_step 20 (prepare_wrapper e p 20) (prepare_live p 20) (position 20 (by decide) (by decide))
    · change granted (atIndex 20) instructions[20]!
      simp [granted, observed, instructions]
    · change ((atIndex 20).writeReg64 .x6
        (((atIndex 20).readReg64 .x6 &&& ~~~(0xffff#64 <<< (16 : Nat))) |||
          ((4#16).zeroExtend 64 <<< (16 : Nat)))).advancePC = atIndex 21
      have previous : (atIndex 20).readReg64 .x6 = 24 := by
        simp [atIndex, prepareState, State.readReg64, State.writeReg64, State.setMem, State.setPC,
          RegFile.read, RegFile.write, Reg.x6, wordJob, copyJob, partOffset, capacity]
      rw [previous]
      have encoding : ((24 : Addr) &&& ~~~(0xffff#64 <<< (16 : Nat))) |||
          ((4#16).zeroExtend 64 <<< (16 : Nat)) = 262168#64 := by decide +kernel
      rw [encoding]
      simp [atIndex, prepareState, State.writeReg64, State.advancePC, State.setMem, State.setPC,
        RegFile.write, Reg.x6, wordJob, copyJob, partOffset, capacity, site, BitVec.add_assoc]
      funext i
      by_cases same : i = 6#5 <;> simp [same]
    · change ((atIndex 20).pc, []) = _
      rw [position 20 (by decide) (by decide)]
  · apply wrapper_step 21 (prepare_wrapper e p 21) (prepare_live p 21) (position 21 (by decide) (by decide))
    · change granted (atIndex 21) instructions[21]!
      simp [granted, observed, instructions]
    · change ((atIndex 21).writeReg64 .x6
        (((atIndex 21).readReg64 .x6 &&& ~~~(0xffff#64 <<< (32 : Nat))) |||
          ((0#16).zeroExtend 64 <<< (32 : Nat)))).advancePC = atIndex 22
      have previous : (atIndex 21).readReg64 .x6 = 262168 := by
        simp [atIndex, prepareState, State.readReg64, State.writeReg64, State.setMem, State.setPC,
          RegFile.read, RegFile.write, Reg.x6, wordJob, copyJob, partOffset, capacity]
      rw [previous]
      have encoding : ((262168 : Addr) &&& ~~~(0xffff#64 <<< (32 : Nat))) |||
          ((0#16).zeroExtend 64 <<< (32 : Nat)) = 262168#64 := by decide +kernel
      rw [encoding]
      simp [atIndex, prepareState, State.writeReg64, State.advancePC, State.setMem, State.setPC,
        RegFile.write, Reg.x6, wordJob, copyJob, partOffset, capacity, site, BitVec.add_assoc]
      funext i
      by_cases same : i = 6#5 <;> simp [same]
    · change ((atIndex 21).pc, []) = _
      rw [position 21 (by decide) (by decide)]
  · apply wrapper_step 22 (prepare_wrapper e p 22) (prepare_live p 22) (position 22 (by decide) (by decide))
    · change granted (atIndex 22) instructions[22]!
      simp [granted, observed, instructions]
    · change ((atIndex 22).writeReg64 .x6
        (((atIndex 22).readReg64 .x6 &&& ~~~(0xffff#64 <<< (48 : Nat))) |||
          ((0#16).zeroExtend 64 <<< (48 : Nat)))).advancePC = atIndex 23
      have previous : (atIndex 22).readReg64 .x6 = 262168 := by
        simp [atIndex, prepareState, State.readReg64, State.writeReg64, State.setMem, State.setPC,
          RegFile.read, RegFile.write, Reg.x6, wordJob, copyJob, partOffset, capacity]
      rw [previous]
      have encoding : ((262168 : Addr) &&& ~~~(0xffff#64 <<< (48 : Nat))) |||
          ((0#16).zeroExtend 64 <<< (48 : Nat)) = 262168#64 := by decide +kernel
      rw [encoding]
      simp [atIndex, prepareState, State.writeReg64, State.advancePC, State.setMem, State.setPC,
        RegFile.write, Reg.x6, wordJob, copyJob, partOffset, capacity, site, BitVec.add_assoc]
      funext i
      by_cases same : i = 6#5 <;> simp [same]
    · change ((atIndex 22).pc, []) = _
      rw [position 22 (by decide) (by decide)]
  · apply wrapper_step 24 (prepare_wrapper e p 24) (prepare_live p 24) (position 24 (by decide) (by decide))
    · change granted (atIndex 24) instructions[24]!
      simp [granted, observed, instructions]
    · change ((atIndex 24).writeReg64 .x6 24).advancePC = atIndex 25
      simp [atIndex, prepareState, State.writeReg64, State.advancePC, State.setMem, State.setPC,
        RegFile.write, Reg.x6, wordJob, copyJob, partOffset, capacity, site, BitVec.add_assoc]
      funext i
      by_cases same : i = 6#5 <;> simp [same]
    · change ((atIndex 24).pc, []) = _
      rw [position 24 (by decide) (by decide)]

private theorem stack_pair {base original scanned records accepted}
    (e : Entry base original records accepted) (p : AtPrepare base original scanned records accepted)
    (i : Fin 31) (offset written : Nat) (a b : Reg)
    (after : 13 < i.val) (beforeCall : i.val < 29)
    (aFit : offset + 8 ≤ 80) (bFit : offset + 8 + 8 ≤ 80)
    (aAlign : offset % 8 = 0) (bAlign : (offset + 8) % 8 = 0)
    (op : instructions[i.val]! = .stp .W64 a b (.Offset .sp (BitVec.ofNat 64 offset)))
    (memory : (prepareState base original scanned records accepted i.val).mem =
      writeJob original ((jobWords records accepted).take written) (updatedCount original records accepted)) :
    let s := prepareState base original scanned records accepted i.val
    Step base s
      ((s.setMem ((s.mem.write64 (slot original offset) (s.readReg64 a)).write64
        (slot original (offset + 8)) (s.readReg64 b))).advancePC)
      (site base i.val, [⟨slot original offset, 8, true⟩, ⟨slot original (offset + 8), 8, true⟩]) := by
  let s := prepareState base original scanned records accepted i.val
  have pos : s.pc = site base i.val := prepare_site p (by omega) beforeCall
  have stack : s.sp = frame original := by
    have no : ¬ i.val ≤ 13 := by omega
    have reg (t : State) (r : Reg) (value : Addr) (h : r ≠ .sp) :
        (t.writeReg64 r value).sp = t.sp := by cases r <;> simp_all [State.writeReg64]
    have proj (c : Prop) [Decidable c] (x y : State) :
        (if c then x else y).sp = (if c then x.sp else y.sp) := by split <;> rfl
    simp [s, prepareState, no, proj, reg, State.setMem, State.setPC, p.stack]
  have aligned : s.spAligned = true := by
    apply (MplexHeader.ARM64.sp_alignment s).mpr
    have addr := stack_slot_nat original 0 (by decide) e.frameExtent
    change (frame original + 0#64).toNat = _ at addr
    simp at addr
    rw [stack, addr]
    have := e.stackAligned
    have := e.frameExtent
    omega
  have addr0 : s.sp + BitVec.ofNat 64 offset = slot original offset := by rw [stack]; rfl
  have addr1 : s.sp + BitVec.ofNat 64 offset + 8 = slot original (offset + 8) := by
    rw [stack, slot, BitVec.ofNat_add, BitVec.add_assoc]
    rfl
  have nextSlot : slot original offset + 8 = slot original (offset + 8) := addr0 ▸ addr1
  have w0 : s.mem.canWrite (slot original offset) 8 = true := by
    rw [memory]
    exact (prepare_grants original records accepted written true _ _).2.trans (e.writeStack offset aAlign aFit)
  have w1 : s.mem.canWrite (slot original (offset + 8)) 8 = true := by
    rw [memory]
    exact (prepare_grants original records accepted written true _ _).2.trans
      (e.writeStack (offset + 8) bAlign bFit)
  have observation : observed s instructions[i.val]! =
      (site base i.val, [⟨slot original offset, 8, true⟩, ⟨slot original (offset + 8), 8, true⟩]) := by
    simp only [op, observed, pos, evalAddrMode, State.readReg64, addr0, addr1]
    rw [nextSlot]
  apply wrapper_step i (prepare_wrapper e p i.val) (prepare_live p i.val) pos
  · change granted s instructions[i.val]!
    refine ⟨?_, ?_⟩
    · intro access member
      rw [observation] at member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl
      · exact w0
      · exact w1
    · rw [op]
      exact fun _ => aligned
  · change (program base).evalInst instructions[i.val]! s = _
    rw [op]
    have nextSlotBits : slot original offset + 8#64 = slot original (offset + 8) := nextSlot
    simp [Program.evalInst, execInstWithSvc, checkAddrSPAligned, evalAddrMode, State.readReg64,
      checkRegSPAligned, AddrMode.baseReg, aligned, w0, w1, Memory.writeSized, addr0, nextSlot, nextSlotBits]
    rfl
  · exact observation

theorem prepare_pairs {base original scanned records accepted}
    (e : Entry base original records accepted) (p : AtPrepare base original scanned records accepted)
    (index offset : Nat) (pair : (index = 18 ∧ offset = 16) ∨ (index = 23 ∧ offset = 32) ∨
      (index = 25 ∧ offset = 48)) :
    Step base (prepareState base original scanned records accepted index)
      (prepareState base original scanned records accepted (index + 1))
      (site base index, [⟨slot original offset, 8, true⟩, ⟨slot original (offset + 8), 8, true⟩]) := by
  rcases pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have step := stack_pair e p 18 16 0 .x6 .xzr
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl
    let pre := prepareState base original scanned records accepted 18
    have applied : (pre.setMem ((pre.mem.write64 (slot original 16) (pre.readReg64 .x6)).write64
        (slot original 24) (pre.readReg64 .xzr))).advancePC =
        prepareState base original scanned records accepted 19 := by
      simp [pre, prepareState, State.readReg64, State.writeReg64, State.advancePC, State.setMem,
        State.setPC, RegFile.read, RegFile.write, Reg.x6, Reg.x3, Reg.x4,
        writeJob, jobWords, wordJob, copyJob, partOffset, capacity, retainedCount, site, BitVec.add_assoc]
    exact applied ▸ step
  · have step := stack_pair e p 23 32 2 .x6 .x3
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl
    let pre := prepareState base original scanned records accepted 23
    have applied : (pre.setMem ((pre.mem.write64 (slot original 32) (pre.readReg64 .x6)).write64
        (slot original 40) (pre.readReg64 .x3))).advancePC =
        prepareState base original scanned records accepted 24 := by
      simp [pre, prepareState, State.readReg64, State.writeReg64, State.advancePC, State.setMem,
        State.setPC, RegFile.read, RegFile.write, Reg.x6, Reg.x3, Reg.x4,
        writeJob, jobWords, wordJob, copyJob, partOffset, capacity, retainedCount, site, BitVec.add_assoc]
    exact applied ▸ step
  · have step := stack_pair e p 25 48 4 .x6 .x4
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl
    let pre := prepareState base original scanned records accepted 25
    have applied : (pre.setMem ((pre.mem.write64 (slot original 48) (pre.readReg64 .x6)).write64
        (slot original 56) (pre.readReg64 .x4))).advancePC =
        prepareState base original scanned records accepted 26 := by
      simp [pre, prepareState, State.readReg64, State.writeReg64, State.advancePC, State.setMem,
        State.setPC, RegFile.read, RegFile.write, Reg.x6, Reg.x3, Reg.x4,
        writeJob, jobWords, wordJob, copyJob, partOffset, capacity, retainedCount, site, BitVec.add_assoc]
    exact applied ▸ step

theorem prepare_call {base original scanned records accepted}
    (e : Entry base original records accepted) (p : AtPrepare base original scanned records accepted) :
    ∀ i : Fin 3, Step base (prepareState base original scanned records accepted (i.val + 26))
      (prepareState base original scanned records accepted (i.val + 27)) (site base (i.val + 26), []) := by
  intro ⟨i, bound⟩
  let atIndex := prepareState base original scanned records accepted
  have each : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  have position (n : Nat) (lo : 13 ≤ n) (hi : n < 29) : (atIndex n).pc = site base n :=
    prepare_site p lo hi
  have addWord (x k : Addr) : (AddWithCarry64 x k false).1 = x + k := by
    simp [AddWithCarry64, BitVec.setWidth_add, BitVec.add_comm]
  rcases each with rfl | rfl | rfl
  · apply wrapper_step 26 (prepare_wrapper e p 26) (prepare_live p 26) (position 26 (by decide) (by decide))
    · change granted (atIndex 26) instructions[26]!
      simp [granted, observed, instructions]
    · change ((atIndex 26).writeReg64 .x0 (AddWithCarry64 (atIndex 26).sp 16 false).1).advancePC =
        atIndex 27
      rw [addWord]
      simp [atIndex, prepareState, State.writeReg64, State.advancePC, State.setMem, State.setPC,
        RegFile.write, Reg.x0, Reg.x2, Reg.x3, Reg.x4, Reg.x6, slot, p.stack, site, BitVec.add_assoc]
    · change ((atIndex 26).pc, []) = _
      rw [position 26 (by decide) (by decide)]
  · apply wrapper_step 27 (prepare_wrapper e p 27) (prepare_live p 27) (position 27 (by decide) (by decide))
    · change granted (atIndex 27) instructions[27]!
      simp [granted, observed, instructions]
    · change ((atIndex 27).writeReg64 .x1 (AddWithCarry64 (atIndex 27).sp 64 false).1).advancePC =
        atIndex 28
      rw [addWord]
      simp [atIndex, prepareState, State.writeReg64, State.advancePC, State.setMem, State.setPC,
        RegFile.write, Reg.x0, Reg.x1, Reg.x2, Reg.x3, Reg.x4, Reg.x6, slot, p.stack, site, BitVec.add_assoc]
    · change ((atIndex 27).pc, []) = _
      rw [position 27 (by decide) (by decide)]
  · apply wrapper_step 28 (prepare_wrapper e p 28) (prepare_live p 28) (position 28 (by decide) (by decide))
    · change granted (atIndex 28) instructions[28]!
      simp [granted, observed, instructions]
    · change (((atIndex 28).writeReg64 .lr ((atIndex 28).pc + 4)).setPC
        ((atIndex 28).pc + (-78224#64))) = atIndex 29
      rw [position 28 (by decide) (by decide), call_target]
      simp [atIndex, prepareState, State.writeReg64, State.setMem, State.setPC, RegFile.write,
        Reg.lr, resume, site, BitVec.add_assoc]
    · change ((atIndex 28).pc, []) = _
      rw [position 28 (by decide) (by decide)]

theorem prepare_exec {base original scanned records accepted}
    (e : Entry base original records accepted) (p : AtPrepare base original scanned records accepted) :
    Retires base (prepareTrace base original) scanned (prepareState base original scanned records accepted 29) := by
  exact .next (prepare_subtract e p) (.next (prepare_store_count e p)
    (.next (prepare_registers e p 0) (.next (prepare_registers e p 1) (.next (prepare_registers e p 2)
    (.next (prepare_pairs e p 18 16 (by decide)) (.next (prepare_literals e p 19 (by decide))
    (.next (prepare_literals e p 20 (by decide)) (.next (prepare_literals e p 21 (by decide))
    (.next (prepare_literals e p 22 (by decide)) (.next (prepare_pairs e p 23 32 (by decide))
    (.next (prepare_literals e p 24 (by decide)) (.next (prepare_pairs e p 25 48 (by decide))
    (.next (prepare_call e p 0) (.next (prepare_call e p 1) (.next (prepare_call e p 2) .done)))))))))))))))

theorem prepared_at_copy {base original scanned records accepted}
    (p : AtPrepare base original scanned records accepted) :
    let ready := prepareState base original scanned records accepted 29
    ready.readReg64 .x0 = slot original 16 ∧ ready.readReg64 .x1 = slot original 64 ∧
      ready.readReg64 .x2 = stateAddress original ∧ ready.readReg64 .lr = resume base ∧
      ready.pc = callee base ∧ ready.status = .Running ∧ ready.sp = frame original ∧
      ready.mem = preparedMemory original records accepted := by
  simp [prepareState, preparedMemory, State.readReg64, State.writeReg64, State.setMem, State.setPC,
    RegFile.read, RegFile.write, Reg.x0, Reg.x1, Reg.x2, Reg.x3, Reg.x4, Reg.x6, Reg.lr,
    p.running, p.stack]
  rfl

theorem read_slot_after {original : State} (memory : Memory)
    {left right : Nat} (leftFit : left + 8 ≤ 80) (rightFit : right + 8 ≤ 80)
    (apart : left + 8 ≤ right ∨ right + 8 ≤ left) (value : Addr) :
    (memory.write64 (slot original right) value).read64 (slot original left) =
      memory.read64 (slot original left) :=
  (Agree.write64 (fun _ _ => rfl) (slot_disjoint original left right leftFit rightFit apart)).read64

theorem prepared_read_job {base original scanned records accepted}
    (p : AtPrepare base original scanned records accepted) :
    Copy.ARM64.readJob (prepareState base original scanned records accepted 29) = wordJob records accepted := by
  let ready := prepareState base original scanned records accepted 29
  obtain ⟨descriptor, _, _, _, _, _, _, memory⟩ := prepared_at_copy p
  let job := wordJob records accepted
  let m0 := updatedCount original records accepted
  let m1 := m0.write64 (slot original 16) job.mode
  let m2 := m1.write64 (slot original 24) job.sourceExtent
  let m3 := m2.write64 (slot original 32) job.stateExtent
  let m4 := m3.write64 (slot original 40) job.sourceOffset
  let m5 := m4.write64 (slot original 48) job.destinationOffset
  let m6 := m5.write64 (slot original 56) job.count
  change ready.mem = m6 at memory
  have field0 : ready.mem.read64 (slot original 16) = job.mode := by
    rw [memory]
    change (m5.write64 (slot original 56) job.count).read64 (slot original 16) = _
    rw [read_slot_after m5 (by decide) (by decide) (by decide)]
    change (m4.write64 (slot original 48) job.destinationOffset).read64 (slot original 16) = _
    rw [read_slot_after m4 (by decide) (by decide) (by decide)]
    change (m3.write64 (slot original 40) job.sourceOffset).read64 (slot original 16) = _
    rw [read_slot_after m3 (by decide) (by decide) (by decide)]
    change (m2.write64 (slot original 32) job.stateExtent).read64 (slot original 16) = _
    rw [read_slot_after m2 (by decide) (by decide) (by decide)]
    change (m1.write64 (slot original 24) job.sourceExtent).read64 (slot original 16) = _
    rw [read_slot_after m1 (by decide) (by decide) (by decide)]
    exact VarintLength.ARM64.read64_after_write64 m0 (slot original 16) job.mode
  have field1 : ready.mem.read64 (slot original 24) = job.sourceExtent := by
    rw [memory]
    change (m5.write64 (slot original 56) job.count).read64 (slot original 24) = _
    rw [read_slot_after m5 (by decide) (by decide) (by decide)]
    change (m4.write64 (slot original 48) job.destinationOffset).read64 (slot original 24) = _
    rw [read_slot_after m4 (by decide) (by decide) (by decide)]
    change (m3.write64 (slot original 40) job.sourceOffset).read64 (slot original 24) = _
    rw [read_slot_after m3 (by decide) (by decide) (by decide)]
    change (m2.write64 (slot original 32) job.stateExtent).read64 (slot original 24) = _
    rw [read_slot_after m2 (by decide) (by decide) (by decide)]
    exact VarintLength.ARM64.read64_after_write64 m1 (slot original 24) job.sourceExtent
  have field2 : ready.mem.read64 (slot original 32) = job.stateExtent := by
    rw [memory]
    change (m5.write64 (slot original 56) job.count).read64 (slot original 32) = _
    rw [read_slot_after m5 (by decide) (by decide) (by decide)]
    change (m4.write64 (slot original 48) job.destinationOffset).read64 (slot original 32) = _
    rw [read_slot_after m4 (by decide) (by decide) (by decide)]
    change (m3.write64 (slot original 40) job.sourceOffset).read64 (slot original 32) = _
    rw [read_slot_after m3 (by decide) (by decide) (by decide)]
    exact VarintLength.ARM64.read64_after_write64 m2 (slot original 32) job.stateExtent
  have field3 : ready.mem.read64 (slot original 40) = job.sourceOffset := by
    rw [memory]
    change (m5.write64 (slot original 56) job.count).read64 (slot original 40) = _
    rw [read_slot_after m5 (by decide) (by decide) (by decide)]
    change (m4.write64 (slot original 48) job.destinationOffset).read64 (slot original 40) = _
    rw [read_slot_after m4 (by decide) (by decide) (by decide)]
    exact VarintLength.ARM64.read64_after_write64 m3 (slot original 40) job.sourceOffset
  have field4 : ready.mem.read64 (slot original 48) = job.destinationOffset := by
    rw [memory]
    change (m5.write64 (slot original 56) job.count).read64 (slot original 48) = _
    rw [read_slot_after m5 (by decide) (by decide) (by decide)]
    exact VarintLength.ARM64.read64_after_write64 m4 (slot original 48) job.destinationOffset
  have field5 : ready.mem.read64 (slot original 56) = job.count := by
    rw [memory]
    exact VarintLength.ARM64.read64_after_write64 m5 (slot original 56) job.count
  have address (offset : Nat) :
      ready.readReg64 .x0 + BitVec.ofNat 64 offset = slot original (16 + offset) := by
    rw [descriptor, slot, slot, BitVec.ofNat_add, BitVec.add_assoc]
  change Copy.ARM64.readJob ready = job
  unfold Copy.ARM64.readJob Copy.ARM64.descriptorWord
  change { mode := ready.mem.read64 (ready.readReg64 .x0 + BitVec.ofNat 64 0)
         , sourceExtent := ready.mem.read64 (ready.readReg64 .x0 + BitVec.ofNat 64 8)
         , stateExtent := ready.mem.read64 (ready.readReg64 .x0 + BitVec.ofNat 64 16)
         , sourceOffset := ready.mem.read64 (ready.readReg64 .x0 + BitVec.ofNat 64 24)
         , destinationOffset := ready.mem.read64 (ready.readReg64 .x0 + BitVec.ofNat 64 32)
         , count := ready.mem.read64 (ready.readReg64 .x0 + BitVec.ofNat 64 40) } = job
  rw [address, address, address, address, address, address]
  rw [field0, field1, field2, field3, field4, field5]

end Libp2p.QEvDrop.ARM64
