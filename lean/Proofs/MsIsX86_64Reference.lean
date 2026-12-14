import Proofs.MsIsX86_64Descriptor
import Proofs.MsIsX86_64Compose

namespace Libp2p.MsIs.X86_64

open X86 Discv5.Baseline
open MplexHeader (Span subspan)
open MplexHeader.X86_64.Memory (Agree)

set_option maxHeartbeats 6000000
set_option maxRecDepth 8000

private theorem evalSame (j k : ByteComparison.Job) (l l' r r' : ByteArray)
    (jEq : j = k) (left : l = l') (right : r = r')
    (ls : l.size = j.leftExtent) (ls' : l'.size = k.leftExtent)
    (rs : r.size = j.rightExtent) (rs' : r'.size = k.rightExtent) :
    ByteComparison.evaluate j l r ls rs = ByteComparison.evaluate k l' r' ls' rs' := by
  subst k l' r'
  rfl

theorem callOutcome {base : Val} {s : Cpu} (e : Entry base s)
    (small : (count s).toNat ≤ maximumComparedBytes) :
    ByteEquality.X86_64.resultValue ((ByteComparison.X86_64.outcome
      (calleeInput base s)).getD false) = result s := by
  let l : Region := ⟨leftBase s, bufferBytes⟩
  let r := rightRegion s
  have lAgree : Agree (callMemory base s) s.mem l.base l.size := by
    have eq := memoryCallAgree e e.recordValid (by simp : recordRegion s ∈
      [recordRegion s, countRegion s, rightRegion s] ++ codeRegions base)
    intro a allowed
    exact eq a (subspan (show 24 + bufferBytes ≤ 160 by decide) allowed)
  have rAgree : Agree (callMemory base s) s.mem r.base r.size :=
    memoryCallAgree e e.rightValid (by simp [r])
  have desc := callDescriptor base s
  have length := callRightLength base s
  have regionL : ByteEquality.X86_64.leftRegion (calleeInput base s) = l := by
    unfold ByteEquality.X86_64.leftRegion
    rw [desc]
    rfl
  have regionR : ByteEquality.X86_64.rightRegion (calleeInput base s) = r := by
    unfold ByteEquality.X86_64.rightRegion
    rw [desc]
    simp [r, rightRegion, small, calleeInput]
  have jobExact : ByteComparison.X86_64.job (calleeInput base s) =
      comparison (held s) (header s) (count s) := by
    unfold ByteComparison.X86_64.job
    rw [desc, length]
    rfl
  have original : (ByteEquality.X86_64.snapshot s.mem r).size = (count s).toNat := by
    rw [ByteEquality.X86_64.snapshot_size]
    simp [r, rightRegion, small]
  have comparisonEq : ByteComparison.X86_64.outcome (calleeInput base s) =
      ByteComparison.evaluate (comparison (held s) (header s) (count s))
        (ByteEquality.X86_64.snapshot s.mem l) (ByteEquality.X86_64.snapshot s.mem r)
        (ByteEquality.X86_64.snapshot_size _ _) original := by
    apply evalSame _ _ _ _ _ _ jobExact
    · rw [regionL]
      exact snapshotAgree lAgree
    · rw [regionR]
      exact snapshotAgree rAgree
  rw [comparisonEq]
  have same := compare_result (held s) (header s) (count s)
    (ByteEquality.X86_64.snapshot s.mem l) (ByteEquality.X86_64.snapshot s.mem r)
    (ByteEquality.X86_64.snapshot_size _ _) original small
  exact congrArg ByteEquality.X86_64.resultValue same

end Libp2p.MsIs.X86_64
