import Proofs.PeerScoreARM64Headers
namespace Libp2p.PeerScore.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

variable {c : Call} {s t u : State} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false


open Params.ARM64 in
theorem parametersBoundary (e : Boundary c s) (lib : Linked c s)
    (h : At c s t c.params) {i : Nat} (hi : i < c.a.q.topicCount)
    (state : t.readReg64 .x0 = c.a.state) (arg1 : t.readReg64 .x1 = c.frame+128)
    (arg2 : t.readReg64 x2 = c.frame+136) (link : t.readReg64 .lr = c.base+132)
    (input : t.mem.read64 (c.frame+128) = word i) :
    Params.ARM64.Entry c.params t ∧
    referenceMemory t = t.mem.write64 (c.frame+136) ((if Params.active (c.a.q.topic i).used (c.a.q.topic i).flags c.a.q.scoring then
        word (Params.paramsOffset c.a.table i) else 0)) ∧
    usedAddress t = c.a.topic i := by
  have out := c.localAt 136 (by decide) (by decide)
  have localIn := c.localAt 128 (by decide) (by decide)
  have size : stateSize t = c.a.extent := by rw [stateSize,state];exact h.frame.size e
  have field : tableField t = c.a.state + 1344 := by rw [tableField,state];try rfl
  have start : (tableStart t).toNat = c.a.table := by rw [tableStart,field];exact h.frame.table e

  have small : i < 2^64 := by
    have len := e.geometry.topics.countBound
    unfold TopicAt.maxTopics at len
    omega

  have len : tableCount t = c.a.q.topicCount := by
    rw [tableCount,field,BitVec.add_assoc];exact h.frame.topicCount e
  have ix : (indexValue t).toNat = i := by rw [indexValue,arg1,input];exact wordExact _ small
  have loc : usedAddress t = c.a.topic i := by
    have startBits : tableStart t = word c.a.table := by
      rw [tableStart,field];exact h.frame.headerValue e 1344 (by decide) e.inputs.table
    rw [usedAddress,state,startBits,indexValue,arg1,input]
    simp [Args.topic,TopicAt.slotOffset,TopicAt.topicStride,word,BitVec.ofNat_add,BitVec.ofNat_mul]
  have usedRd : c.a.readable (c.a.topic i) 8 := by
    simpa [word] using e.geometry.topicRead (k:=0) hi (by decide)
  have flagsRd : c.a.readable (c.a.topic i+8) 8 := e.geometry.topicRead (k:=8) hi (by decide)
  have scoreRd : c.a.readable (c.a.state+920) 8 := e.geometry.headerRead (k:=920) (by decide)
  constructor
  · constructor
    · exact lib.parametersLoaded h.frame
    · exact h.live
    · exact h.ipAt
    · rw [size,start,len]; exact e.geometry.topics
    · rw [ix,len]; exact hi
    · rw [state,size];exact Nat.le_of_lt e.geometry.stateRange
    · rw [state,size];exact h.frame.readState e
    · rw [arg1];exact e.stackRange (i:=128) (n:=8) (by decide)
    · rw [arg2];exact e.stackRange (i:=136) (n:=8) (by decide)
    · rw [field];exact h.frame.canRead e (e.geometry.headerRead (k:=1344) (by decide))
    · rw [loc];exact h.frame.canRead e usedRd
    · rw [flagsAddress,loc];exact h.frame.canRead e flagsRd
    · rw [scoringAddress,state];exact h.frame.canRead e scoreRd
    · rw [arg1];exact h.frame.read _ _ (e.reads _ (.inl localIn))
    · rw [arg2];exact h.frame.write _ _ (e.writes _ (.inl out))
    · rw [state,arg1,arg2]
      exact ⟨e.geometry.stateAligned,e.slotAligned 128 (by decide) (by decide),
        e.slotAligned 136 (by decide) (by decide)⟩
    · rw [arg1,arg2]
      rintro x ⟨j,rfl⟩ (inState | inSlot)
      · rw [InState,state,size] at inState
        exact e.stateFree out _ ⟨j.val,j.isLt,rfl⟩ inState
      · obtain ⟨v,eq⟩ := inSlot
        exact e.isolated _ (c.localAt 128 (by decide) (by decide)) _ out
          (Ne.symm (c.apartAt (j:=128) (k:=136) (by decide) (by decide))) _ ⟨j.val,j.isLt,rfl⟩ ⟨v.val,v.isLt,eq⟩
    · rw [arg2]
      exact fun i j eq => lib.parametersApart _ (.inl (e.slot _ out _ ⟨i.val,i.isLt,rfl⟩)) ⟨j.val,j.isLt,eq⟩
    · rw [link]
      exact fun i eq => lib.parametersReturn ⟨4*i.val,by omega,eq⟩
    · rw [h.stack];exact e.aligned
  · refine ⟨?_,loc⟩
    have data := e.inputs.topic i hi
    have u0 : used t = (c.a.q.topic i).used := by
      rw [used,loc];exact (h.frame.wordAt e usedRd).trans data.used
    have f0 : flags t = (c.a.q.topic i).flags := by
      rw [flags,flagsAddress,loc];exact (h.frame.wordAt e flagsRd).trans data.flags
    have s0 : scoring t = c.a.q.scoring := by
      rw [scoring,scoringAddress,state];exact (h.frame.wordAt e scoreRd).trans e.inputs.scoring
    rw [referenceMemory,arg2,resultOffset,Params.result,start,ix,u0,f0,s0]

end Libp2p.PeerScore.ARM64
