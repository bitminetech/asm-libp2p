import Proofs.MsIsRISCV64Grants

namespace Libp2p.MsIs.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open QEvent.RISCV64 (Machine Observation)
open VarintLength.RISCV64 (patchWord address_offset region_contains_offset applyPeerWrites)
open ByteComparison.RISCV64 (jobAddress stackRegion linkSlot writeRegions readJob publicTrace)
set_option maxRecDepth 7000
set_option maxHeartbeats 3500000

variable {c : Call} {p : Placement} {s t u : Machine}

theorem nestedSeparate (e : Entry c p s) {a b : Address}
    (ha : (stackRegion c.job).Contains a) (hb : c.frame.Contains b)
    (hi : c.job.toNat ≤ b.toNat) : p.physical a ≠ p.physical b := by
  apply e.injectiveFrame a b ((nestedPart e).2 _ ha) hb
  rw [comparatorStack] at ha
  change _ ∧ a.toNat < c.stackBase.toNat + 16 at ha
  have lo := e.stackLower
  unfold Call.job at hi
  unfold Call.stackBase at ha
  rw [BitVec.toNat_sub_of_le (show (64 : Address) ≤ c.stack from BitVec.le_def.mpr (by change 64 ≤ _; omega))] at hi
  rw [BitVec.toNat_sub_of_le (show (80 : Address) ≤ c.stack from BitVec.le_def.mpr lo)] at ha
  change c.stack.toNat - 64 ≤ b.toNat at hi
  change _ ∧ a.toNat < c.stack.toNat - 80 + 16 at ha
  intro same
  subst b
  omega

theorem inputPrivate (e : Entry c p s) {r : Region} (hr : r ∈ compareInputs c)
    {a b : Address} (ha : (stackRegion c.job).Contains a) (hb : r.Contains b) :
    p.physical a ≠ p.physical b := by
  simp only [compareInputs,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl
  · exact nestedSeparate e ha ((jobPart e 40 (by decide)).2 b hb) hb.1
  · exact e.framePrivate c.recordRegion (by simp [Call.inputs]) a ((nestedPart e).2 a ha) b
      ((leftPart e).2 b hb)
  · exact e.framePrivate c.rightRegion (by simp [Call.inputs]) a ((nestedPart e).2 a ha) b hb

theorem separateResult (e : Entry c p s) {r : Region} (hr : r ∈ compareInputs c)
    {a b : Address} (ha : c.outputRegion.Contains a) (hb : r.Contains b) :
    p.physical a ≠ p.physical b := by
  simp only [compareInputs,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl
  · exact Ne.symm (outputApart e b ((jobPart e 40 (by decide)).2 b hb) a ha)
  · exact e.outputPrivate c.recordRegion (by simp [Call.inputs]) a ha b ((leftPart e).2 b hb)
  · exact e.outputPrivate c.rightRegion (by simp [Call.inputs]) a ha b hb

theorem calleePCs (e : Entry c p s) :
    (∀ i, c.compareText.Contains (ByteComparison.RISCV64.sitePC (callee c.base) i)) ∧
    (∀ i, c.equalText.Contains (ByteEquality.RISCV64.sitePC (ByteComparison.RISCV64.callee (callee c.base)) i)) := by
  constructor
  · intro i
    exact region_contains_offset c.compareText (e.valid _ (by simp [Call.protected,Call.code]))
      _ ((show ∀ j, (ByteComparison.RISCV64.siteAt j).offset < 80 by decide +kernel) i)
  · intro i
    exact region_contains_offset c.equalText (e.valid _ (by simp [Call.protected,Call.code]))
      _ ((show ∀ j, (ByteEquality.RISCV64.siteAt j).offset < 106 by decide +kernel) i)

theorem compareEntry (e : Entry c p s) (small : c.count.toNat ≤ maximumComparedBytes)
    (st : Stable p s t) (loaded : Loaded c p t) (data : readJob p t c.job = compareDescriptor c)
    (pc : t.regs.get? .PC = some (callee c.base)) (link : t.regs.get? .x1 = some (resume c.base))
    (sp : t.regs.get? .x2 = some c.job) (job : t.regs.get? .x10 = some c.job)
    (left : t.regs.get? .x11 = some c.left) (right : t.regs.get? .x12 = some c.right)
    (out : t.regs.get? .x13 = some c.out) :
    ByteComparison.RISCV64.Entry p (callee c.base) c.job c.left c.right c.out c.job
      (resume c.base) (compareInputs c) t := by
  have leafData : ByteEquality.RISCV64.readJob p t c.job = (compareDescriptor c).leaf :=
    congrArg ByteComparison.RISCV64.Descriptor.leaf data
  have valid := e.valid c.equalText (by simp [Call.protected,Call.code])
  have resumed : c.text.Contains (resume c.base) :=
    region_contains_offset c.text (e.valid _ (by simp [Call.protected,Call.code])) 60 (show 60 < 70 by decide)
  have apart := e.codeApart
  simp only [Call.code,List.pairwise_cons,List.mem_cons,List.not_mem_nil,or_false,
    forall_eq_or_imp,forall_eq,List.Pairwise.nil,and_true] at apart
  have leafNext : c.compareText.Contains (ByteComparison.RISCV64.sequentialTarget (callee c.base) 20) := by
    change c.compareText.Contains (callee c.base + 68#64 + 4#64)
    rw [BitVec.add_assoc]
    exact region_contains_offset c.compareText (e.valid _ (by simp [Call.protected,Call.code])) 72 (show 72 < 80 by decide)
  have rr : c.rightRegion = ⟨c.right,c.count.toNat⟩ := by simp [Call.rightRegion,small]
  have rightValid := e.valid c.rightRegion (by simp [Call.protected,Call.inputs])
  rw [rr] at rightValid
  have lAlign := e.abiAligned c.record (by simp)
  have la : c.left.toNat % 8 = 0 := by
    unfold Call.left
    rw [BitVec.toNat_add]
    change (c.record.toNat + 24) % 2^64 % 8 = 0
    omega
  have desc := descriptorGrant e st
  refine ⟨compareBoundary e st,?_,loaded.compare,
    e.valid c.compareText (by simp [Call.protected,Call.code]),e.codeAligned c.compareText (by simp [Call.code]),?_,
    ?_,?_,siteEven e 20,sp,link,job,left,right,out,desc,stackGrant e st,mismatchGrant e st,
    ?_,fun v h => e.unmasked v (comparatorStable st h) _,fun v h => e.userRAM v (comparatorStable st h),
    fun _ ha _ hr _ hb => inputPrivate e hr ha hb,?_,
    fun a ha b hb => Ne.symm (outputApart e b ((nestedPart e).2 b hb) a ha)⟩
  · refine ⟨fun v h => leafBoundary e st h,valid,loaded.equal,?_,by simp [compareInputs],?_,?_,
      (jobPart e 40 (by decide)).1,?_,?_,output_valid e,jobAligned e,la,
      e.abiAligned _ (by simp),e.abiAligned _ (by simp),fun _ ha _ hr _ hb => separateResult e hr ha hb,?_⟩
    · intro r hr a ha i hi
      exact physicalWriteApart e hr (text:=c.equalText) (by simp [Call.code]) a ha _
        (region_contains_offset _ valid i (Nat.lt_of_lt_of_le hi
          (show ByteEquality.RISCV64.image.length ≤ 106 by decide +kernel)))
    · rw [leafData]
      exact List.mem_cons_of_mem _ List.mem_cons_self
    · rw [leafData]
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (rr ▸ List.mem_cons_self))
    · rw [leafData]
      exact (leftPart e).1
    · rw [leafData]
      exact rightValid
    · intro i eq
      exact apart.2.1 _ leafNext (eq ▸ (calleePCs e).2 i)
  · change t.regs.get? .PC = some (callee c.base + 0#64)
    rw [BitVec.add_zero,pc]
  · intro i eq
    exact apart.1.1 _ resumed (eq ▸ (calleePCs e).1 i)
  · intro i eq
    exact apart.1.2 _ resumed (eq ▸ (calleePCs e).2 i)
  · rw [comparatorLink]
    exact fun v h => e.read v (comparatorStable st h) _ (slot_read c 1)
  · intro a ha off ho i hi
    have inside := desc.span off ho i hi
    exact nestedSeparate e ha ((jobPart e 48 (by decide)).2 _ inside) inside.1

end Libp2p.MsIs.RISCV64
