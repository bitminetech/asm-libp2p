import Requirements.ByteEqualityARM64Equal
import Proofs.ByteEqualityARM64Finish

namespace Libp2p.ByteEquality.ARM64

open Arm64
open Libp2p.VarintLength.ARM64 (compareFlags)

theorem snapshot_get (mem : Memory) (span : Discv5.Baseline.Region) (i : Nat) (h : i < span.size) :
    (snapshot mem span)[i]'(by rw [snapshot_size]; exact h) =
      UInt8.ofBitVec (byteAt mem span.base i) := by
  change (Array.ofFn (fun j : Fin span.size => UInt8.ofBitVec (byteAt mem span.base j.val)))[i]'_
    = _
  rw [Array.getElem_ofFn]

theorem resultWord {s : State} (good : (descriptor s).toJob.Valid) :
    let j := descriptor s
    let lhs := byteAt s.mem (s.readReg64 .x1 + j.leftOffset)
    let rhs := byteAt s.mem (s.readReg64 .x2 + j.rightOffset)
    outcome s = some (decide (prefixDifference lhs rhs j.count.toNat = 0#8)) := by
  dsimp only
  unfold outcome
  apply evaluate_valid _ _ _ _ _ good
  · intro i hi
    change i < (descriptor s).count.toNat at hi
    have inside : (descriptor s).leftOffset.toNat + i < (leftRegion s).size := by
      have h := good.1
      change (descriptor s).leftOffset.toNat + (descriptor s).count.toNat ≤
        (descriptor s).leftExtent.toNat at h
      change (descriptor s).leftOffset.toNat + _ < (descriptor s).leftExtent.toNat
      omega
    change _ = ((snapshot s.mem (leftRegion s))[(descriptor s).leftOffset.toNat + i]'(
      by rw [snapshot_size]; exact inside)).toBitVec
    rw [snapshot_get s.mem (leftRegion s) _ inside]
    change _ = UInt8.toBitVec (UInt8.ofBitVec (byteAt s.mem (s.readReg64 .x1) _))
    simp [byteAt, BitVec.ofNat_add, BitVec.add_assoc]
  · intro i hi
    change i < (descriptor s).count.toNat at hi
    have inside : (descriptor s).rightOffset.toNat + i < (rightRegion s).size := by
      have h := good.2
      change (descriptor s).rightOffset.toNat + (descriptor s).count.toNat ≤
        (descriptor s).rightExtent.toNat at h
      change (descriptor s).rightOffset.toNat + _ < (descriptor s).rightExtent.toNat
      omega
    change _ = ((snapshot s.mem (rightRegion s))[(descriptor s).rightOffset.toNat + i]'(
      by rw [snapshot_size]; exact inside)).toBitVec
    rw [snapshot_get s.mem (rightRegion s) _ inside]
    change _ = UInt8.toBitVec (UInt8.ofBitVec (byteAt s.mem (s.readReg64 .x2) _))
    simp [byteAt, BitVec.ofNat_add, BitVec.add_assoc]

theorem positiveWord (d : BitVec 8) :
    (if d.zeroExtend 64 = 0#64 then 1 else 0) = resultValue (decide (d = 0#8)) := by
  have zeros : d.zeroExtend 64 = 0#64 ↔ d = 0#8 := by
    constructor
    · intro h
      have truncated := congrArg (BitVec.setWidth 8) h
      simpa [BitVec.zeroExtend] using truncated
    · intro h
      rw [h]
      rfl
  unfold resultValue
  by_cases z : d = 0#8
  · rw [if_pos (zeros.mpr z)]
    simp [z]
  · rw [if_neg (fun h => z (zeros.mp h))]
    simp [z]

set_option maxHeartbeats 1200000 in
theorem call {base : Address} {s : State} (entry : Entry base s) :
    ∃ t, Serial base s t ∧ t.pc = s.readReg64 .lr ∧ t.status = s.status ∧
      t.mem = resultMemory s ∧ t.readReg64 .x0 = expectedStatus s ∧
      ((descriptor s).toJob.Valid → t.readReg64 x7 = 0#64 ∧ t.readReg64 x8 = 0#64 ∧
        t.readReg64 x9 = 0#64 ∧ t.pstate = compareFlags 0 0) := by
  let j := descriptor s
  let lhs := s.readReg64 .x1 + j.leftOffset
  let rhs := s.readReg64 .x2 + j.rightOffset
  obtain ⟨u, front, memory, status, _, out, lr, checked⟩ :=
    prepare entry.image entry.live entry.pc entry.jobRead
  change (if j.toJob.Valid then
    u.pc = pcAt base 18 ∧ u.readReg64 .x1 = lhs ∧ u.readReg64 .x2 = rhs ∧
      u.readReg64 x6 = j.count ∧ u.readReg64 x7 = 0#64 else u.pc = pcAt base 34) at checked
  have imageU : ImageLoaded base u.mem := memory ▸ entry.image
  have runningU := status.trans entry.live
  by_cases good : j.toJob.Valid
  · rw [if_pos good] at checked
    obtain ⟨atLoop, left, right, count, acc⟩ := checked
    have canL (i : Nat) (inside : i < j.count.toNat) :
        u.mem.canRead (lhs + BitVec.ofNat 64 (0 + i)) 1 = true := by
      rw [Nat.zero_add]
      change u.mem.canRead ((s.readReg64 .x1 + j.leftOffset) + BitVec.ofNat 64 i) 1 = true
      have offsetWord : BitVec.ofNat 64 j.leftOffset.toNat = j.leftOffset := by simp
      rw [memory, BitVec.add_assoc, ← offsetWord, ← BitVec.ofNat_add]
      apply entry.leftRead
      have h := good.1
      change j.leftOffset.toNat + j.count.toNat ≤ (leftRegion s).size at h
      omega
    have canR (i : Nat) (inside : i < j.count.toNat) :
        u.mem.canRead (rhs + BitVec.ofNat 64 (0 + i)) 1 = true := by
      rw [Nat.zero_add]
      change u.mem.canRead ((s.readReg64 .x2 + j.rightOffset) + BitVec.ofNat 64 i) 1 = true
      have offsetWord : BitVec.ofNat 64 j.rightOffset.toNat = j.rightOffset := by simp
      rw [memory, BitVec.add_assoc, ← offsetWord, ← BitVec.ofNat_add]
      apply entry.rightRead
      have h := good.2
      change j.rightOffset.toNat + j.count.toNat ≤ (rightRegion s).size at h
      omega
    obtain ⟨v, loop, loopPC, loopMem, loopStatus, _, _, remaining, value, _, loopOut, loopLR, _⟩ :=
      repeatPass (originL := lhs) (originR := rhs) 0 j.count.toNat imageU runningU atLoop
        (by rw [count]; exact Nat.le_refl _) (by simpa using left) (by simpa using right) (by simpa using acc) canL canR
    have empty : v.readReg64 x6 = 0#64 := by
      apply BitVec.eq_of_toNat_eq
      rw [remaining, count, Nat.sub_self]
      rfl
    have writable : v.mem.canWrite (v.readReg64 .x3) 8 = true := by
      rw [loopMem, memory, loopOut, out]
      exact entry.outputWrite
    have separated : OutputSeparated base (v.readReg64 .x3) := by
      rw [loopOut, out]
      exact entry.outputApartImage
    obtain ⟨t, finish, mem, pc, finalStatus, result, a, b, c, flags⟩ :=
      succeed (loopMem ▸ imageU) (loopStatus.trans runningU) loopPC empty writable separated
    have reference := resultWord good
    dsimp only at reference
    let d := prefixDifference (byteAt s.mem lhs) (byteAt s.mem rhs) j.count.toNat
    change outcome s = some (decide (d = 0#8)) at reference
    have accWord : v.readReg64 x7 = d.zeroExtend 64 := by
      simpa only [loopMem, memory, Nat.zero_add, d] using value
    refine ⟨t, ?_, pc.trans (loopLR.trans lr), finalStatus.trans (loopStatus.trans status), ?_,
      ?_, fun _ => ⟨a, b, c, flags⟩⟩
    · rw [loopOut, out] at finish
      unfold Serial callSites trace callEvents
      simp only [show descriptor s = j by rfl, if_pos good]
      exact front.trans (loop.trans finish)
    · rw [mem, loopMem, memory, loopOut, out, accWord, positiveWord, resultMemory, reference]
    · simp [expectedStatus, reference, result]
  · rw [if_neg good] at checked
    have rejectRun := reject imageU runningU checked
    dsimp only at rejectRun
    have reference : outcome s = none := by
      unfold outcome evaluate
      exact dif_neg good
    refine ⟨(u.writeReg64 .x0 1).setPC (u.readReg64 .lr), ?_, lr, status, ?_, ?_, fun h => False.elim (good h)⟩
    · unfold Serial callSites trace callEvents
      simp only [show descriptor s = j by rfl, if_neg good]
      exact front.trans rejectRun
    · exact memory.trans (by simp [resultMemory, reference])
    · simp [expectedStatus, reference]
      rfl

theorem firstReturn {base : Address} {s : State} (entry : Entry base s) :
    ∃ t, Serial base s t ∧ t.pc = s.readReg64 .lr ∧
      StepsUntil (program base) (fun u => u.pc = s.readReg64 .lr) s t ∧
      t.status = s.status ∧ t.mem = resultMemory s ∧
      t.readReg64 .x0 = expectedStatus s := by
  obtain ⟨t, steps, pc, status, memory, result, _⟩ := call entry
  exact ⟨t, steps, pc, Run.first_return steps entry.returnOutside, status, memory, result⟩

theorem publicTrace : PublicTraceClaim := by
  intro base s t _ _ j job left right out
  simp only [trace, j, job, left, right, out]

theorem publicRuns {base : Address} {s t : State}
    (leftEntry : Entry base s) (rightEntry : Entry base t)
    (job : descriptor s = descriptor t)
    (jobBase : s.readReg64 .x0 = t.readReg64 .x0)
    (leftBase : s.readReg64 .x1 = t.readReg64 .x1)
    (rightBase : s.readReg64 .x2 = t.readReg64 .x2)
    (outBase : s.readReg64 .x3 = t.readReg64 .x3) :
    ∃ s' t', Run base (callSites (descriptor s)) (trace base s) s s' ∧
      Run base (callSites (descriptor s)) (trace base s) t t' ∧
      s'.pc = s.readReg64 .lr ∧ t'.pc = t.readReg64 .lr ∧
      s'.readReg64 .x0 = t'.readReg64 .x0 := by
  obtain ⟨s', sn, spc, _, _, sr, _⟩ := call leftEntry
  obtain ⟨t', tn, tpc, _, _, tr, _⟩ := call rightEntry
  have events := publicTrace base s t leftEntry rightEntry job jobBase leftBase rightBase outBase
  have status (u : State) : expectedStatus u = if (descriptor u).toJob.Valid then 0 else 1 := by
    unfold expectedStatus outcome evaluate
    split <;> simp_all
  unfold Serial at tn
  rw [← job, ← events] at tn
  exact ⟨s', t', sn, tn, spc, tpc, by rw [sr, tr, status s, status t, job]⟩

end Libp2p.ByteEquality.ARM64
