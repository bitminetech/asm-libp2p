import Proofs.QEvDropARM64Trace
import Proofs.CopyARM64Equal

namespace Libp2p.QEvDrop.ARM64

open Arm64
open MplexHeader (Span)

theorem Retires.append {base : Addr} {a b c : State} {head tail : List Copy.ARM64.Event}
    (front : Retires base head a b) (suffix : Retires base tail b c) :
    Retires base (head ++ tail) a c := by
  induction front with
  | done => exact suffix
  | next step _ ih => exact .next step (ih suffix)

private theorem lift_copy {base : Addr} {s t : State} {events : List Copy.ARM64.Event}
    (run : Copy.ARM64.Observed (callee base) events s t) : Retires base events s t := by
  induction run with
  | done => exact .done
  | @step before after final index trace instruction tail ih =>
    have inBody : Span (callee base) 184 before.pc := by
      cases instruction with
      | exec pc _ _ =>
        rw [pc]
        exact ⟨4 * index.val, by have := index.isLt; omega, rfl⟩
    exact .next (.copy inBody (.step instruction (.done after))) ih

set_option maxRecDepth 10000 in
private theorem planned_range (s : State) (records : Events) (accepted : Nat)
    (valid : accepts records) (separate : Addr) :
    Copy.wordPlan (wordJob records accepted) separate (stateAddress s) =
      (0, some (sourceAddress s records accepted, partAddress s, BitVec.ofNat 64 (retainedCount records accepted))) := by
  have limits := valid.1
  have conserve := count_conservation records accepted
  have fitSkip : partOffset + removed records accepted < 2^64 := by
    unfold partOffset capacity at *
    omega
  have fitCount : byteCount (remaining records accepted) < 2^64 := by
    unfold capacity at limits
    omega
  have serialized : (wordJob records accepted).toJob = copyJob records accepted := by
    unfold wordJob Copy.WordJob.toJob copyJob
    congr
    · exact Nat.mod_eq_of_lt fitSkip
    · exact Nat.mod_eq_of_lt fitCount
  rw [Copy.wordPlan_exact, serialized, resolve_copy records accepted _ _ valid]
  simp [sourceAddress, partAddress, retainedCount, partOffset, BitVec.ofNat_add, BitVec.add_assoc]


/-- Use the existing Copy theorem for the real destination/source/count once the wrapper has built its descriptor. -/
theorem copy_linked {base : Addr} {original ready : State} {records : Events} {accepted : Nat}
    (valid : accepts records)
    (entered : Copy.ARM64.Entry (callee base) ready 0 (partOffset + capacity))
    (descriptor : ready.readReg64 .x0 = slot original 16)
    (fromState : ready.readReg64 .x2 = stateAddress original)
    (job : Copy.ARM64.readJob ready = wordJob records accepted)
    (continuation : ready.readReg64 .lr = resume base) :
    ∃ t, Retires base (copyTrace base original records accepted) ready t ∧
      t.pc = resume base ∧ t.status = .Running ∧ t.readReg64 .x0 = 0 ∧
      Copy.ARM64.Preserves ready t ∧
      Copy.ARM64.Shadow t.mem
        (Copy.reference (Copy.ARM64.byteView ready.mem)
          (sourceAddress original records accepted).toNat (partAddress original).toNat
          (retainedCount records accepted)) ∧
      (∀ address, t.mem.perm address = ready.mem.perm address) ∧
      t.mem = Copy.ARM64.mixedMemory ready.mem (sourceAddress original records accepted)
        (partAddress original) (retainedCount records accepted) := by
  have selected : Copy.ARM64.callPlan ready =
      (0, some (sourceAddress original records accepted, partAddress original,
        BitVec.ofNat 64 (retainedCount records accepted))) := by
    unfold Copy.ARM64.callPlan
    rw [job, fromState]
    exact planned_range original records accepted valid _
  have exactTrace : Copy.ARM64.callTrace (callee base) ready = copyTrace base original records accepted := by
    simp [Copy.ARM64.callTrace, copyTrace, descriptor, job, selected]
  let src := sourceAddress original records accepted
  let dst := partAddress original
  let count := BitVec.ofNat 64 (retainedCount records accepted)
  have plan : (Copy.wordPlan (Copy.ARM64.readJob ready) (ready.readReg64 .x1) (ready.readReg64 .x2)).2 =
      some (src, dst, count) := congrArg Prod.snd selected
  have rights := Copy.ARM64.payloadRights entered.layout entered.buffers entered.sourceMatch entered.stateMatch plan
  obtain ⟨a, validation, aPC, aMem, aStatus, aRegisters⟩ :=
    Copy.ARM64.validationPlan entered.image entered.live entered.pc entered.descriptorRead
  obtain ⟨aSource, aDest, aCount⟩ := aRegisters src dst count plan
  have loopPC : a.pc = Copy.ARM64.sitePC (callee base) 29 := by
    change a.pc = Copy.ARM64.sitePC (callee base) (Copy.ARM64.planStatusSite (Copy.ARM64.callPlan ready)) at aPC
    rw [selected] at aPC
    exact aPC
  obtain ⟨b, payloadRun, bPC, bLive, bImage, bMem⟩ := Copy.ARM64.runPayload
    (aMem ▸ entered.image) (aStatus.trans entered.live) loopPC
    (by rw [aSource, aDest, aCount, aMem]; exact rights.words)
    (by rw [aSource, aDest, aCount, aMem]; exact rights.bytes)
  rw [aSource, aDest, aCount] at payloadRun
  rw [aSource, aDest, aCount, aMem] at bMem
  obtain ⟨t, finished, tPC, tStatus, tMem, tLive⟩ := Copy.ARM64.finish
    Copy.ARM64.success (Or.inl rfl) bImage bLive bPC
  have preReturn := validation.trans payloadRun
  have stepped : Copy.ARM64.Serial (callee base) ready t := by
    unfold Copy.ARM64.Serial Copy.ARM64.callTrace
    rw [selected]
    simpa only [Copy.ARM64.outcomeEvents, Copy.ARM64.exitEvents, Copy.ARM64.exitFor, List.append_assoc]
      using preReturn.trans finished
  have sameWord : count.toNat = retainedCount records accepted := by
    have bound := valid.1
    have accounting := count_conservation records accepted
    have countSmall : retainedCount records accepted < 2^64 := by
      unfold retainedCount
      unfold capacity at bound
      omega
    exact Nat.mod_eq_of_lt countSmall
  have exactMemory : t.mem = Copy.ARM64.mixedMemory ready.mem src dst (retainedCount records accepted) := by
    rw [tMem, bMem, sameWord]
  have outcome : Copy.ARM64.Shadow t.mem
      (Copy.reference (Copy.ARM64.byteView ready.mem) src.toNat dst.toNat (retainedCount records accepted)) := by
    rw [exactMemory, ← sameWord]
    simpa only [BitVec.ofNat_toNat] using Copy.ARM64.mixedMemory_exact ready.mem
      src.toNat dst.toNat count.toNat rights.sourceFit rights.destinationFit rights.overlap
  rw [← exactTrace]
  exact ⟨t, lift_copy stepped, tPC.trans ((Copy.ARM64.staysLR preReturn).trans continuation),
    tLive.trans bLive, tStatus, stepped.preserves, outcome,
    by rw [exactMemory]; exact Copy.ARM64.mixedPerm _ _ _ _, exactMemory⟩

end Libp2p.QEvDrop.ARM64
