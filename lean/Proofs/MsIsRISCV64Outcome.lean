import Proofs.MsIsRISCV64Frame

namespace Libp2p.MsIs.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open QEvent.RISCV64 (Machine Observation)
open VarintLength.RISCV64 (patchWord address_offset region_contains_offset applyPeerWrites)
open ByteComparison.RISCV64 (jobAddress stackRegion linkSlot writeRegions readJob publicTrace)
set_option maxRecDepth 7000
set_option maxHeartbeats 3500000

variable {c : Call} {p : Placement} {s t u : Machine}

open ByteEquality.RISCV64 (snapshot snapshot_size)
open ByteComparison.RISCV64 (outcome saveLinkState mapped_equal)

theorem snapshotEq {a : Address} {n : Nat}
    (same : ∀ i < n, (p.view t).byteAt (a + BitVec.ofNat 64 i) =
      (p.view s).byteAt (a + BitVec.ofNat 64 i)) : snapshot p t a n = snapshot p s a n := by
  unfold snapshot
  congr 1
  apply Array.ext
  · simp
  · intro i first _
    simp only [Array.getElem_ofFn]
    exact congrArg UInt8.ofBitVec (same i (by simpa using first))

theorem referenceWord (e : Entry c p s) (small : c.count.toNat ≤ maximumComparedBytes)
    (frame : Frame c p s t) (data : readJob p t c.job = compareDescriptor c) :
    result p c s = (if (outcome p t c.job c.left c.right).getD false then 1 else 0) := by
  have left : snapshot p t c.left bufferBytes = snapshot p s c.left bufferBytes :=
    snapshotEq fun i hi => frame.inputs e (r:=c.recordRegion) (by simp [Call.inputs])
      ((leftPart e).2 _ (region_contains_offset _ (leftPart e).1 i hi))
  have rr : c.rightRegion.size = c.count.toNat := by simp [Call.rightRegion,small]
  have right : snapshot p t c.right c.count.toNat = snapshot p s c.right c.count.toNat := by
    apply snapshotEq
    intro i hi
    exact frame.inputs e (r:=c.rightRegion) (by simp [Call.inputs])
      (region_contains_offset _ (e.valid c.rightRegion (by simp [Call.protected,Call.inputs]))
        i (rr.symm ▸ hi))
  unfold result outcome
  rw [rr,data,← left,← right]
  rw [← compare_result c.held c.header c.count _ _ (snapshot_size p t c.left _)
     (snapshot_size p t c.right _) small]
  rfl

theorem childResult (e : Entry c p s) (small : c.count.toNat ≤ maximumComparedBytes)
    (st : Stable p s t) (data : readJob p t c.job = compareDescriptor c)
    (mem : t.mem = (prepared c p s).mem)
    (post : ByteComparison.RISCV64.Result p (callee c.base) c.job c.left c.right c.out
        c.job (resume c.base) t u) : mappedBytes (p.view u) c.out 8 = result p c s := by
  let scratch := saveLinkState p (callee c.base) c.job (resume c.base) t
  have zero : mappedBytes (p.view scratch) c.out 8 = 0 := by
    apply Eq.trans _ ((word_mem (p:=p) (s:=t) (t:=prepared c p s) (a:=c.out) mem).trans (preparedWord e))
    apply mapped_equal
    intro i hi
    exact ByteComparison.RISCV64.saveLink_outside (ra:=resume c.base)
      (stackGrant e st) _ (fun a ha => outputApart e a ((nestedPart e).2 a ha) _ (outputSpan e i hi))
  rw [referenceWord e small ((preparedFrame e).mem mem) data]
  have m := post.2
  cases h : outcome p t c.job c.left c.right with
  | none =>
    rw [h] at m
    exact (word_mem (p:=p) (s:=u) (t:=scratch) (a:=c.out) m).trans zero
  | some b =>
    rw [h] at m
    let value : Address := if b then 1 else 0
    exact (word_mem (p:=p) (s:=u) (a:=c.out)
      (t:=VarintPut.RISCV64.patchWord scratch (p.physical c.out) value) m).trans
      (ByteComparison.RISCV64.mapped_saved_word p scratch _ value (e.contiguous _ (Or.inr rfl)))

theorem childLink (e : Entry c p s) (mem : t.mem = (prepared c p s).mem)
    (frame : ByteComparison.RISCV64.Frame p (writeRegions c.job c.out) t u) :
    mappedBytes (p.view u) (c.slot 8) 8 = c.returnPC := by
  apply Eq.trans _ (savedLink e (t:=t) mem)
  apply mapped_equal
  intro i hi
  apply frame.view_outside
  intro r hr a ha
  simp only [writeRegions,List.mem_cons,List.not_mem_nil,or_false] at hr
  have span := slotSpan e 8 i hi
  rcases hr with rfl|rfl
  · apply nestedSeparate e ha span
    have lo := e.stackLower
    change c.stackBase.toNat ≤ _ ∧ _ < c.stackBase.toNat + 80 at span
    change c.job.toNat ≤ (c.stackBase + BitVec.ofNat 64 64 + BitVec.ofNat 64 i).toNat
    unfold Call.job Call.stackBase
    rw [address_offset, BitVec.toNat_add,BitVec.toNat_ofNat,
      BitVec.toNat_sub_of_le (show (80 : Address) ≤ c.stack from BitVec.le_def.mpr lo),
      BitVec.toNat_sub_of_le (show (64 : Address) ≤ c.stack from BitVec.le_def.mpr (by change 64 ≤ _; omega))]
    change c.stack.toNat - 64 ≤ (c.stack.toNat - 80 + (64 + i) % 2^64) % 2^64
    have := c.stack.isLt
    omega
  · exact Ne.symm (outputApart e _ span a ha)

theorem childLoaded (e : Entry c p s) (l : Loaded c p t)
    (frame : ByteComparison.RISCV64.Frame p (writeRegions c.job c.out) t u) : Loaded c p u := by
  have keep (r : Region) (hr : r ∈ c.code) (i : Nat) (hi : i < r.size) :
      (p.view u).byteAt (r.base + BitVec.ofNat 64 i) =
      (p.view t).byteAt (r.base + BitVec.ofNat 64 i) :=
    frame.view_outside _ fun _ hw a ha => physicalWriteApart e hw hr a ha _
      (region_contains_offset r (e.valid r (by simp [Call.protected,hr])) i hi)
  refine ⟨fun i hi => (keep c.text (by simp [Call.code]) i ?_).trans (l.wrapper i hi),
    fun i hi => (keep c.compareText (by simp [Call.code]) i ?_).trans (l.compare i hi),
    fun i hi => (keep c.equalText (by simp [Call.code]) i ?_).trans (l.equal i hi)⟩
  · exact Nat.lt_of_lt_of_le hi (show image.length ≤ 70 by decide +kernel)
  · exact Nat.lt_of_lt_of_le hi (show ByteComparison.RISCV64.image.length ≤ 80 by decide +kernel)
  · exact Nat.lt_of_lt_of_le hi (show ByteEquality.RISCV64.image.length ≤ 106 by decide +kernel)

end Libp2p.MsIs.RISCV64
