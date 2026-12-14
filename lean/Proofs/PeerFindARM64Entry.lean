import Proofs.PeerFindARM64Layout

namespace Libp2p.PeerFind.ARM64
open Arm64
open ByteEquality.ARM64 (Event)
open MplexHeader (Disjoint Span subspan)
open MplexHeader.ARM64.Memory (Agree write64_canRead)
open Discv5.Baseline (Region)
set_option maxRecDepth 6000
set_option maxHeartbeats 2200000

structure Prepared (base left right : Address) (t : State) : Prop where
  pc : t.pc = compareAt base
  live : t.status = .Running
  link : t.readReg64 .lr = resume base
  job : t.readReg64 .x0 = t.sp + 96#64
  a : t.readReg64 .x1 = left
  b : t.readReg64 .x2 = right
  out : t.readReg64 .x3 = t.sp + 144#64
  lenL : (ByteEquality.ARM64.descriptor t).leftExtent = 48#64
  lenR : (ByteEquality.ARM64.descriptor t).rightExtent = 48#64

theorem stack_bounds {sp : Address} {m : Memory} (st : StackGrant sp m) :
    (sp + 96#64).toNat % 8 = 0 ∧ (sp + 144#64).toNat % 8 = 0 ∧
    Region.Valid ⟨sp + 96#64, 48⟩ ∧ Region.Valid ⟨sp + 96#64, 40⟩ ∧
    Region.Valid ⟨sp + 144#64, 8⟩ := by
  have hi := st.high
  have al := st.aligned
  simp only [Region.Valid, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem ready_leaf {base left right : Address} {t : State}
    (p : Prepared base left right t) (st : StackGrant t.sp t.mem)
    (c : CodeGrant base t.sp t.mem) (l : IDGrant t.sp left t.mem)
    (r : IDGrant t.sp right t.mem) :
    ByteEquality.ARM64.Entry (ByteComparison.ARM64.callee (compareAt base))
      (ByteComparison.ARM64.leafInput (compareAt base) t) := by
  let v := ByteComparison.ARM64.leafInput (compareAt base) t
  have a0 : v.readReg64 .x0 = t.sp + 96#64 := p.job
  have a1 : v.readReg64 .x1 = left := p.a
  have a2 : v.readReg64 .x2 = right := p.b
  have a3 : v.readReg64 .x3 = t.sp + 144#64 := p.out
  have d : ByteEquality.ARM64.descriptor v = ByteEquality.ARM64.descriptor t := rfl
  have lhs : ByteEquality.ARM64.leftRegion v = ⟨left,48⟩ := by
    simp [ByteEquality.ARM64.leftRegion,a1,d,p.lenL]
  have rhs : ByteEquality.ARM64.rightRegion v = ⟨right,48⟩ := by
    simp [ByteEquality.ARM64.rightRegion,a2,d,p.lenR]
  have job : ByteEquality.ARM64.jobRegion v = ⟨t.sp + 96#64,40⟩ := by
    rw [ByteEquality.ARM64.jobRegion,a0]
  have out : ByteEquality.ARM64.resultRegion v = ⟨t.sp + 144#64,8⟩ := by
    rw [ByteEquality.ARM64.resultRegion,a3]
  obtain ⟨ja, oa, _, jf, ofit⟩ := stack_bounds st
  change ByteEquality.ARM64.Entry _ v
  refine {
    pc := by change _ = _ + 0#64; rw [BitVec.add_zero]; rfl
    live := p.live
    image := c.equality
    returnOutside := (call_links base).2.2
    stackAlign := st.aligned
    jobAlign := by rw [a0]; exact ja
    leftAlign := by rw [a1]; exact l.aligned
    rightAlign := by rw [a2]; exact r.aligned
    outputAlign := by rw [a3]; exact oa
    jobFit := by rw [job]; exact jf
    leftFit := by rw [lhs]; exact l.fit
    rightFit := by rw [rhs]; exact r.fit
    outputFit := by rw [out]; exact ofit
    outputApartJob := ?_
    outputApartLeft := by rw [out,lhs]; exact id_result_apart l
    outputApartRight := by rw [out,rhs]; exact id_result_apart r
    outputApartImage := by rw [a3]; exact leaf_separation c
    jobRead := ?_
    leftRead := by rw [lhs,a1]; exact l.reads
    rightRead := by rw [rhs,a2]; exact r.reads
    outputWrite := by rw [a3]; exact st.writes 144 (by decide) }
  · rw [out,job]
    intro a ha hb
    obtain ⟨i,hi,eq⟩ := in_span hb
    exact (stack_parts t.sp).2.2 a ⟨i,by omega,eq⟩ (in_span ha)
  · simp only [ByteEquality.ARM64.jobReadable,a0,BitVec.add_assoc]
    exact ⟨st.reads 96 (by decide),st.reads 104 (by decide),st.reads 112 (by decide),
      st.reads 120 (by decide),st.reads 128 (by decide)⟩

theorem ready_comparison {base left right : Address} {t : State}
    (p : Prepared base left right t) (st : StackGrant t.sp t.mem)
    (c : CodeGrant base t.sp t.mem) (l : IDGrant t.sp left t.mem)
    (r : IDGrant t.sp right t.mem) :
    ByteComparison.ARM64.Entry (compareAt base) t := by
  obtain ⟨ja,oa,jo⟩ := stack_parts t.sp
  refine {
    pc := by change t.pc = compareAt base + 0#64; rw [BitVec.add_zero,p.pc]
    image := c.comparison
    leaf := ready_leaf p st c l r
    outside := by rw [p.link]; exact (call_links base).1
    outsideLeaf := by rw [p.link]; exact (call_links base).2.1
    frameNonwrap := st.low
    descriptorFit := by rw [p.job]; exact (stack_bounds st).2.2.1
    rightLengthRead := by rw [p.job,BitVec.add_assoc]; exact st.reads 136 (by decide)
    frameReads := st.nestedRead
    frameWrites := st.nestedWrite
    frameApartJob := by rw [p.job]; exact ja
    frameApartLeft := by rw [p.a,ByteEquality.ARM64.leftRegion,p.lenL]; exact lower_away l.separate
    frameApartRight := by rw [p.b,ByteEquality.ARM64.rightRegion,p.lenR]; exact lower_away r.separate
    frameApartOutput := by rw [p.out]; exact oa
    frameApartImage := lower_away c.comparisonAway
    frameApartLeaf := lower_away c.equalityAway
    outputApartImage := ?_
    outputApartJob := by rw [p.job,p.out]; exact jo }
  rw [p.out]
  exact fun a ha hb => upper_away c.comparisonAway a ha (subspan (offset := 144) (by decide) hb)

#print axioms ready_comparison
end Libp2p.PeerFind.ARM64
