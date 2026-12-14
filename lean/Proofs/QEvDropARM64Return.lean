import Proofs.QEvDropARM64Serial

namespace Libp2p.QEvDrop.ARM64

open Arm64
open MplexHeader (Span Disjoint subspan)
open MplexHeader.ARM64.Memory (Agree)

set_option linter.unusedSimpArgs false

private theorem pass_frame (wide : Bool) (n : Nat) (m : Memory) (src dst a : Addr)
    (apart : ∀ i < Copy.ARM64.passWidth wide * n, a ≠ dst + BitVec.ofNat 64 i) :
    (Copy.ARM64.passesMemory wide n m src dst).cells a = m.cells a := by
  induction n generalizing m src dst with
  | zero => rfl
  | succ n ih =>
    have stride : 0 < Copy.ARM64.passWidth wide := by cases wide <;> decide
    unfold Copy.ARM64.passesMemory
    rw [ih]
    · cases wide
      · have h := apart 0 (by rw [Nat.mul_succ]; omega)
        simp only [BitVec.add_zero] at h
        simp [Copy.ARM64.passMemory, Memory.write8, h]
      · apply MplexHeader.ARM64.Memory.write64_outside
        rintro ⟨offset, within, equal⟩
        exact apart offset (by simp [Copy.ARM64.passWidth, Nat.mul_succ]; omega) equal
    · intro offset small
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      apply apart
      rw [Nat.mul_succ]
      omega

private theorem mixed_frame (m : Memory) (src dst a : Addr) (count : Nat)
    (apart : ∀ i < count, a ≠ dst + BitVec.ofNat 64 i) :
    (Copy.ARM64.mixedMemory m src dst count).cells a = m.cells a := by
  unfold Copy.ARM64.mixedMemory
  rw [pass_frame false, pass_frame true]
  · intro offset small
    apply apart
    simp [Copy.ARM64.passWidth] at small
    omega
  · intro offset small
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    apply apart
    simp [Copy.ARM64.passWidth] at small
    omega

theorem copied_agrees {s t : State} {records : Events} {accepted : Nat} {a : Addr} {length : Nat}
    (memory : t.mem = Copy.ARM64.mixedMemory (preparedMemory s records accepted)
      (sourceAddress s records accepted) (partAddress s) (retainedCount records accepted))
    (valid : accepts records)
    (stateApart : Disjoint a length (stateAddress s) (partOffset + capacity)) :
    Agree t.mem (preparedMemory s records accepted) a length := by
  intro byte within
  rw [memory]
  apply mixed_frame
  intro i small same
  have bound := valid.1
  have split := count_conservation records accepted
  unfold retainedCount at small
  apply stateApart byte within
  refine ⟨24 + i, ?_, ?_⟩
  · unfold partOffset
    omega
  · simpa only [BitVec.ofNat_add, partAddress, BitVec.add_assoc] using same

private theorem saved_slot {original : State} {records : Events} {accepted : Nat}
    (apart : Disjoint (stateAddress original) (partOffset + capacity) (frame original) 80)
    (offset : Nat) (index : offset = 0 ∨ offset = 8) :
    let value := if offset = 0 then original.readReg64 .x29 else original.readReg64 .lr
    (preparedMemory original records accepted).read64 (slot original offset) = value := by
  let job := wordJob records accepted
  have kept (m : Memory) (other : Nat) (value : Addr)
      (otherFits : other + 8 ≤ 80) (apart : offset + 8 ≤ other ∨ other + 8 ≤ offset) :
      (m.write64 (slot original other) value).read64 (slot original offset) =
        m.read64 (slot original offset) :=
    read_slot_after m (by rcases index with rfl | rfl <;> decide) otherFits apart value
  unfold preparedMemory writeJob jobWords
  change let m := updatedCount original records accepted
         let m := (m.write64 (slot original 16) job.mode).write64 (slot original 24) job.sourceExtent
         let m := (m.write64 (slot original 32) job.stateExtent).write64 (slot original 40) job.sourceOffset
         ((m.write64 (slot original 48) job.destinationOffset).write64
           (slot original 56) job.count).read64 (slot original offset) = _
  dsimp only
  have earlier : offset + 8 ≤ 16 := by rcases index with rfl | rfl <;> decide
  simp only [kept _ 56 _ (by decide) (Or.inl (by omega)),
    kept _ 48 _ (by decide) (Or.inl (by omega)), kept _ 40 _ (by decide) (Or.inl (by omega)),
    kept _ 32 _ (by decide) (Or.inl (by omega)), kept _ 24 _ (by decide) (Or.inl (by omega)),
    kept _ 16 _ (by decide) (Or.inl earlier)]
  have countFrame : Disjoint (slot original offset) 8 (countAddress original) 8 := by
    intro a inStack inCount
    have fit : offset + 8 ≤ 80 := by rcases index with rfl | rfl <;> decide
    exact apart a (subspan (offset := 16) (size := 8) (by decide) inCount) (subspan fit inStack)
  unfold updatedCount
  rw [(Agree.write64 (fun _ _ => rfl) countFrame).read64]
  rcases index with rfl | rfl
  · change ((original.mem.write64 (slot original 0) (original.readReg64 .x29)).write64
      (slot original 8) (original.readReg64 .lr)).read64 (slot original 0) = original.readReg64 .x29
    rw [read_slot_after _ (by decide) (by decide) (by decide)]
    exact VarintLength.ARM64.read64_after_write64 _ _ _
  · exact VarintLength.ARM64.read64_after_write64 _ _ _

private theorem restored_wrapper {base : Addr} {original returned : State} {records : Events} {accepted : Nat}
    (e : Entry base original records accepted)
    (memory : returned.mem = Copy.ARM64.mixedMemory (preparedMemory original records accepted)
      (sourceAddress original records accepted) (partAddress original) (retainedCount records accepted)) :
    HasImage base returned.mem := by
  intro i
  obtain ⟨aligned, executable, word⟩ := e.wrapper i
  have disjoint : Disjoint base 124 (stateAddress original) (partOffset + capacity) :=
    fun p wr state => e.stateWrapper p state wr
  have m := (copied_agrees memory e.valid disjoint).trans
    (prepare_agree original records accepted 6 (by simp) true e.wrapperFrame disjoint)
  have localImage := m.subspan (offset := 4 * i.val) (size := 4) (by have := i.isLt; omega)
  exact ⟨aligned, localImage.canExec.trans executable, localImage.read32.trans word⟩

theorem return_exec {base original returned records accepted}
    (e : Entry base original records accepted)
    (atReturn : returned.pc = resume base) (live : returned.status = .Running)
    (stack : returned.sp = frame original)
    (memory : returned.mem = Copy.ARM64.mixedMemory (preparedMemory original records accepted)
      (sourceAddress original records accepted) (partAddress original) (retainedCount records accepted)) :
    let restored := ((returned.writeReg64 .x29 (original.readReg64 .x29)).writeReg64 .lr
      (original.readReg64 .lr)).writeReg64 .sp original.sp
    let final := restored.setPC (original.readReg64 .lr)
    Retires base (returnTrace base original) returned final := by
  let restored := ((returned.writeReg64 .x29 (original.readReg64 .x29)).writeReg64 .lr
    (original.readReg64 .lr)).writeReg64 .sp original.sp
  let next := restored.setPC (site base 30)
  let final := restored.setPC (original.readReg64 .lr)
  let overlap : Disjoint (frame original) 80 (stateAddress original) (partOffset + capacity) :=
    fun a inside state => e.stateFrame a state inside
  have kept := copied_agrees memory e.valid overlap
  have load (offset : Nat) (ix : offset = 0 ∨ offset = 8) :
      returned.mem.canRead (slot original offset) 8 = true ∧
      returned.mem.read64 (slot original offset) =
        if offset = 0 then original.readReg64 .x29 else original.readReg64 .lr := by
    have fit : offset + 8 ≤ 80 := by rcases ix with rfl | rfl <;> decide
    have align : offset % 8 = 0 := by rcases ix with rfl | rfl <;> decide
    have region := kept.subspan (offset := offset) (size := 8) fit
    exact ⟨region.canRead.trans ((prepare_grants original records accepted 6 true _ _).1
      (e.readStack offset align fit)), region.read64.trans (saved_slot e.stateFrame offset ix)⟩
  obtain ⟨read0, val0⟩ := load 0 (Or.inl rfl)
  obtain ⟨read8, val8⟩ := load 8 (Or.inr rfl)
  have addr0 : returned.sp = slot original 0 := by rw [stack]; simp [slot]
  have addr8 : returned.sp + 8#64 = slot original 8 := by rw [stack]; rfl
  have addr8' : returned.sp + 8 = slot original 8 := addr8
  have back : returned.sp + 80#64 = original.sp := by
    rw [stack]
    exact BitVec.sub_add_cancel _ _
  have slots : slot original 0 + 8#64 = slot original 8 := addr0 ▸ addr8
  have restoredSP : slot original 0 + 80#64 = original.sp := addr0 ▸ back
  have aligned : returned.spAligned = true := by
    apply (MplexHeader.ARM64.sp_alignment returned).mpr
    have at0 := stack_slot_nat original 0 (by decide) e.frameExtent
    rw [← addr0] at at0
    rw [at0]
    have := e.frameExtent
    have := e.stackAligned
    omega
  have fetch := restored_wrapper e memory
  have observation : observed returned instructions[29]! =
      (site base 29, [⟨slot original 0, 8, false⟩, ⟨slot original 8, 8, false⟩]) := by
    simp [observed, instructions, evalAddrMode, State.readReg64, atReturn, resume, addr0, addr8, addr8', slots]
  have reload : Step base returned next
      (site base 29, [⟨slot original 0, 8, false⟩, ⟨slot original 8, 8, false⟩]) := by
    apply wrapper_step 29 fetch live atReturn
    · change granted returned instructions[29]!
      refine ⟨?_, fun _ => aligned⟩
      intro access member
      rw [observation] at member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl
      · exact read0
      · exact read8
    · change (program base).evalInst instructions[29]! returned = next
      simp [instructions, Program.evalInst, execInstWithSvc, checkAddrSPAligned, evalAddrMode,
        State.readReg64, checkRegSPAligned, AddrMode.baseReg, aligned, Memory.readSized,
        addr0, addr8, addr8', slots, read0, read8, val0, val8, back, restoredSP, next, restored,
        State.advancePC, State.setPC, State.writeReg, State.writeReg64, atReturn, resume, site, BitVec.add_assoc,
        Reg.x29, Reg.lr]
    · exact observation
  have branch : Step base next final (site base 30, []) := by
    have nextImage : HasImage base next.mem := fetch
    have nextLive : next.status = .Running := live
    apply wrapper_step 30 nextImage nextLive rfl
    · change granted next instructions[30]!
      simp [granted, observed, instructions]
    · change next.setPC (next.readReg64 .lr) = final
      simp [next, final, restored, State.setPC, State.readReg64, State.writeReg64, RegFile.read,
        RegFile.write, Reg.lr, Reg.x29]
    · rfl
  exact .next reload (.next branch .done)

theorem full_serial {base original records accepted} (e : Entry base original records accepted) :
    ∃ t, Retires base (trace base original records accepted) original t ∧
      t.pc = original.readReg64 .lr ∧ t.sp = original.sp ∧ t.status = .Running ∧
      t.readReg64 .x0 = 0 ∧
      Copy.ARM64.Shadow t.mem (Copy.reference (Copy.ARM64.byteView (preparedMemory original records accepted))
        (sourceAddress original records accepted).toNat (partAddress original).toNat
        (retainedCount records accepted)) ∧
      (∀ address, t.mem.perm address = (preparedMemory original records accepted).perm address) := by
  obtain ⟨scanned, before, body, position, running, status, keep, prepared, shadow, perm, memory, readyStack, _⟩ :=
    through_copy e
  let ready := prepareState base original scanned records accepted 29
  have stack : before.sp = frame original := by
    have projection := congrArg State.sp keep.1
    have same : before.sp = ready.sp := projection
    rw [same]
    exact readyStack
  have actual := return_exec e position running stack (by rw [memory, prepared])
  let final := (((before.writeReg64 .x29 (original.readReg64 .x29)).writeReg64 .lr
    (original.readReg64 .lr)).writeReg64 .sp original.sp).setPC (original.readReg64 .lr)
  refine ⟨final, body.append actual, rfl, rfl, running, status, ?_, ?_⟩
  · simpa only [prepared] using shadow
  · simpa only [prepared] using perm

end Libp2p.QEvDrop.ARM64
