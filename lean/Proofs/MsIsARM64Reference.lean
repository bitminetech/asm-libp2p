import Proofs.MsIsARM64Entry

namespace Libp2p.MsIs.ARM64

open Arm64 Discv5.Baseline
open MplexHeader (subspan)
open MplexHeader.ARM64.Memory (Agree)

set_option maxRecDepth 8000
set_option maxHeartbeats 5000000

private theorem evalSame (j k : ByteComparison.Job) (l l' r r' : ByteArray)
    (jEq : j = k) (left : l = l') (right : r = r')
    (ls : l.size = j.leftExtent) (ls' : l'.size = k.leftExtent)
    (rs : r.size = j.rightExtent) (rs' : r'.size = k.rightExtent) :
    ByteComparison.evaluate j l r ls rs = ByteComparison.evaluate k l' r' ls' rs' := by
  subst k l' r'
  rfl

private theorem snapshotAgree {m n : Memory} {r : Region} (h : Agree m n r.base r.size) :
    ByteEquality.ARM64.snapshot m r = ByteEquality.ARM64.snapshot n r := by
  unfold ByteEquality.ARM64.snapshot
  congr 1
  apply Array.ext
  · simp
  · intro i hm hn
    rw [Array.getElem_ofFn, Array.getElem_ofFn]
    have hi : i < r.size := by simpa using hm
    change UInt8.ofBitVec (m.read8 (r.base + BitVec.ofNat 64 i)) = _
    exact congrArg UInt8.ofBitVec (Agree.read8 (h _ ⟨i, hi, rfl⟩))

theorem rightLengthAtCall {base : Address} {s : State} (e : Entry base s) :
    ByteComparison.ARM64.rightLength (calleeInput base s) = count s := by
  change (written s 9).read64 (stackWord s 4 + 40#64) = _
  rw [show stackWord s 4 + 40#64 = stackWord s 9 from slotAdjacent s 4 5]
  exact saved base s e 7

theorem callOutcome {base : Address} {s : State} (e : Entry base s)
    (small : (count s).toNat ≤ maximumComparedBytes) :
    ByteEquality.ARM64.resultValue
      ((ByteComparison.ARM64.outcome (calleeInput base s)).getD false) = result s := by
  let v := calleeInput base s
  let l := leftRegion s
  let r := rightRegion s
  have lAgree : Agree v.mem s.mem l.base l.size := by
    have recordAgree := callAgrees e e.recordValid (by simp : recordRegion s ∈
      [recordRegion s, lengthRegion s, rightRegion s] ++ codeRegions base)
    exact recordAgree.subspan (offset := 24) (size := 136) (show 24 + 136 ≤ 160 by decide)
  have rAgree : Agree v.mem s.mem r.base r.size :=
    callAgrees e e.rightValid (by simp [r])
  have areas := callDescriptorRegions e small
  have jobExact : ByteComparison.ARM64.job v = comparison (held s) (header s) (count s) := by
    unfold ByteComparison.ARM64.job
    change ByteComparison.Job.mk (ByteEquality.ARM64.descriptor (calleeInput base s)).toJob
      (ByteComparison.ARM64.rightLength (calleeInput base s)).toNat = _
    rw [descriptorAtCall e, rightLengthAtCall e]
    rfl
  have original : (ByteEquality.ARM64.snapshot s.mem r).size = (count s).toNat := by
    rw [ByteEquality.ARM64.snapshot_size]
    simp [r, rightRegion, small]
  have comparisonEq : ByteComparison.ARM64.outcome v =
      ByteComparison.evaluate (comparison (held s) (header s) (count s))
        (ByteEquality.ARM64.snapshot s.mem l) (ByteEquality.ARM64.snapshot s.mem r)
        (ByteEquality.ARM64.snapshot_size _ _) original := by
    apply evalSame _ _ _ _ _ _ jobExact
    · change ByteEquality.ARM64.snapshot v.mem (ByteEquality.ARM64.leftRegion (calleeInput base s)) = _
      rw [areas.1]
      exact snapshotAgree lAgree
    · change ByteEquality.ARM64.snapshot v.mem (ByteEquality.ARM64.rightRegion (calleeInput base s)) = _
      rw [areas.2]
      exact snapshotAgree rAgree
    · exact ByteEquality.ARM64.snapshot_size _ _
    · exact ByteEquality.ARM64.snapshot_size _ _
  change ByteEquality.ARM64.resultValue ((ByteComparison.ARM64.outcome v).getD false) = _
  rw [comparisonEq]
  exact congrArg ByteEquality.ARM64.resultValue
    (compare_result (held s) (header s) (count s) (ByteEquality.ARM64.snapshot s.mem l)
      (ByteEquality.ARM64.snapshot s.mem r) (ByteEquality.ARM64.snapshot_size _ _) original small)

end Libp2p.MsIs.ARM64
