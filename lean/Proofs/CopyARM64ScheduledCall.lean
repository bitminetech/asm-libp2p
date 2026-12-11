import Proofs.CopyARM64Schedule

namespace Libp2p.Copy.ARM64

open Arm64
open Libp2p.VarintLength.ARM64 (patchState applyStateWrites)

def peerBytes (writes : List Peer) : List PeerWrite :=
  writes.map fun w => (w.1.toNat, UInt8.ofBitVec w.2)

theorem shadowPatch {s : State} {m : Copy.Memory} {peer : Word} {value : BitVec 8}
    (shadow : Shadow s.mem m) :
    Shadow (patchState s peer value).mem (put m peer.toNat (UInt8.ofBitVec value)) := by
  intro addr bound
  have represented : (BitVec.ofNat 64 addr).toNat = addr := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound]
  have same : BitVec.ofNat 64 addr = peer ↔ addr = peer.toNat := by
    rw [← BitVec.toNat_inj, represented]
  by_cases hit : addr = peer.toNat
  · simp [byteView, patchState, State.setMem, Arm64.Memory.read8, Arm64.Memory.write8, put, hit]
  · have ne : BitVec.ofNat 64 addr ≠ peer := fun e => hit (same.mp e)
    change UInt8.ofBitVec ((s.mem.write8 peer value).read8 (BitVec.ofNat 64 addr)) = _
    rw [read8_patch _ _ _ _ ne]
    simpa only [put, if_neg hit] using shadow addr bound

theorem shadowPatches {s : State} {m : Copy.Memory} (shadow : Shadow s.mem m)
    (writes : List Peer) :
    Shadow (applyStateWrites s writes).mem (applyWrites (peerBytes writes) m) := by
  induction writes generalizing s m with
  | nil => exact shadow
  | cons w tail ih =>
    exact ih (shadowPatch (peer := w.1) (value := w.2) shadow)

theorem patchesPreserve {s : State} (writes : List Peer) :
    Preserves s (applyStateWrites s writes) ∧
      (applyStateWrites s writes).pc = s.pc ∧
      (applyStateWrites s writes).regs = s.regs ∧
      (applyStateWrites s writes).status = s.status := by
  induction writes generalizing s with
  | nil => exact ⟨⟨rfl, fun _ _ => rfl⟩, rfl, rfl, rfl⟩
  | cons w tail ih =>
    simpa only [applyStateWrites, List.foldl_cons] using ih (s := patchState s w.1 w.2)

def peerOutcomeBytes (m : Arm64.Memory) (writes : List Peer) :
    Option (Word × Word × Word) → Copy.Memory
  | none => applyWrites (peerBytes writes) (byteView m)
  | some (src, dst, count) =>
      reference (applyWrites (peerBytes writes) (byteView m)) src.toNat dst.toNat count.toNat

theorem peersOutcome (m : Arm64.Memory) (result : Option (Word × Word × Word))
    (writes : List Peer)
    (apart : ∀ src dst count, result = some (src, dst, count) →
      Away src.toNat dst.toNat count.toNat (peerBytes writes)) :
    applyWrites (peerBytes writes) (outcomeBytes m result) = peerOutcomeBytes m writes result := by
  cases result with
  | none => rfl
  | some triple =>
    obtain ⟨src, dst, count⟩ := triple
    exact (peers_commute_reference _ _ _ _ _ (apart src dst count rfl)).symm

set_option maxHeartbeats 1400000 in
theorem invokeScheduled {base : Word} {s : State}
    (image : ImageLoaded base s.mem) (live : s.status = .Running)
    (entry : s.pc = sitePC base 0) (readable : readableDescriptor s)
    (stopOutside : ∀ i : Site, s.readReg64 .lr ≠ sitePC base i)
    (rights : ∀ src dst count, (wordPlan (readJob s) (s.readReg64 .x1) (s.readReg64 .x2)).2 =
      some (src, dst, count) → PayloadRights base s.mem src dst count)
    (slots : List (List Peer))
    (size : slots.length = (validationEvents base (s.readReg64 .x0) (readJob s) ++
      outcomeEvents base (wordPlan (readJob s) (s.readReg64 .x1) (s.readReg64 .x2))).length + 1)
    (apart : ∀ w ∈ slots.flatten, ∀ event ∈ validationEvents base (s.readReg64 .x0) (readJob s) ++
      outcomeEvents base (wordPlan (readJob s) (s.readReg64 .x1) (s.readReg64 .x2)), Spares w.1 event)
    (ranges : ∀ src dst count, (wordPlan (readJob s) (s.readReg64 .x1) (s.readReg64 .x2)).2 =
      some (src, dst, count) → Away src.toNat dst.toNat count.toNat (peerBytes slots.flatten)) :
    let plan := wordPlan (readJob s) (s.readReg64 .x1) (s.readReg64 .x2)
    ∃ t, Scheduled base slots
        (validationEvents base (s.readReg64 .x0) (readJob s) ++ outcomeEvents base plan) s t ∧
      t.pc = s.readReg64 .lr ∧ t.readReg64 .x0 = BitVec.ofNat 64 plan.1 ∧
      Preserves s t ∧ t.status = .Running ∧
      Shadow t.mem (peerOutcomeBytes s.mem slots.flatten plan.2) := by
  obtain ⟨t, run, _, pc, status, keep, running, expected, _⟩ :=
    invoke image live entry readable stopOutside rights
  let final := applyStateWrites t slots.flatten
  have schedule := run.schedule slots size apart
  obtain ⟨retained, finalPC, finalRegs, finalStatus⟩ := patchesPreserve (s := t) slots.flatten
  have finalEq : final.readReg64 .x0 = t.readReg64 .x0 := by
    change (if (0#5 == 31#5) then 0#64 else final.regs.read 0#5) = _
    rw [show final.regs = _ from finalRegs]
    rfl
  have finalABI : Preserves s final :=
    ⟨retained.1.trans keep.1, fun r h => (retained.2 r h).trans (keep.2 r h)⟩
  have shadow := shadowPatches expected slots.flatten
  rw [peersOutcome _ _ _ ranges] at shadow
  exact ⟨final, schedule, finalPC.trans pc, finalEq.trans status,
    finalABI, finalStatus.trans running, shadow⟩

end Libp2p.Copy.ARM64
