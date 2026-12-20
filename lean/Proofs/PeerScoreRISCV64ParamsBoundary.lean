import Proofs.PeerScoreRISCV64Headers
noncomputable section
namespace Libp2p.PeerScore.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Discv5.Baseline
open Discv5.RISCV64.LinuxRAM
open Binary64 (File)
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
variable {c : Call} {p : Mapping} {s t u : Machine} {f : File}



theorem parametersBoundary (e : Boundary c p s) (lib : Linked c p s) (st : Stable p s t)
    (h : Same c p s t) {i : Nat} (hi : i < c.a.q.topicCount)
    (input : loadWord p t (c.frame + 144) = word i) :
    Params.RISCV64.Boundary (c.parametersCall i) p t ∧
      (c.parametersCall i).result p t = (if Params.active (c.a.q.topic i).used (c.a.q.topic i).flags c.a.q.scoring then
        word (Params.paramsOffset c.a.table i) else 0) := by
  let a := c.parametersCall i
  have out : c.localWord a.output := c.localAt 152 (by decide) (by decide)
  have localIn : c.localWord a.input := c.localAt 144 (by decide) (by decide)

  have small : i < 2^64 := by
    have len := e.geometry.topics.countBound
    unfold TopicAt.maxTopics at len
    omega

  have start : (a.start p t).toNat = c.a.table := h.table e
  have size : a.count p t = c.a.q.topicCount := by
    change (loadWord p t (c.a.state + 1344 + 8)).toNat = _
    rw [BitVec.add_assoc]
    exact h.topicCount e
  have ix : (a.index p t).toNat = i := (congrArg BitVec.toNat input).trans (wordExact _ small)
  have field : c.a.readable a.tableField 8 := e.geometry.headerRead (k:=1344) (by decide)
  have used : c.a.readable a.usedAddress 8 := by
    change c.a.readable (c.a.topic i) 8
    simpa [word] using e.geometry.topicRead (k:=0) hi (by decide)
  have flags : c.a.readable a.flagsAddress 8 := e.geometry.topicRead (k:=8) hi (by decide)
  have score : c.a.readable a.scoringAddress 8 := e.geometry.headerRead (k:=920) (by decide)

  have access : ∀ x, Params.RISCV64.Readable a x → c.access x 8 := by
    rintro x (rfl | rfl | rfl | rfl | rfl)
    · exact .inl ⟨rfl,localIn⟩
    · exact .inr field
    · exact .inr used
    · exact .inr flags
    · exact .inr score
  change Params.RISCV64.Boundary a p t ∧ a.result p t = _
  constructor
  · refine ⟨?_,?_, h.size e,?_,lib.parameters.valid,e.stateRange,lib.readable,
      e.stackRange (i:=144) (n:=8) (by decide),e.stackRange (i:=152) (n:=8) (by decide),lib.parameters.even,
      lib.parameters.returnEven,lib.parametersOutside,e.geometry.stateAligned,e.slotAligned 144 (by decide),
      e.slotAligned 152 (by decide),fun _ h' => e.commonProfile (st.parameters h'),
      fun _ h' => lib.parameters.fetch _ (st.parameters h'),
      fun _ h' x r => e.read _ (st.parameters h') _ _ (access x r),
      fun _ h' x r => e.readUnmasked _ (st.parameters h') _ _ (access x r),
      fun _ h' => e.dataProfile _ (st.parameters h'),
      fun _ h' => e.write _ (st.parameters h') _ (.inl out),?_,?_,e.codeApart out lib.parameters.apart,?_,
      e.stateApart out,e.codeApart out lib.parameters.link⟩
    · rw [start,size]; exact e.geometry.topics
    · change word (TopicAt.slotOffset c.a.table i) = loadWord p t (c.a.state + 1344) + loadWord p t (c.frame + 144) * 456
      have tab : loadWord p t (c.a.state + 1344) = word c.a.table := h.headerValue e 1344 (by decide) e.inputs.table
      rw [tab,input,TopicAt.slotOffset,word,BitVec.ofNat_add,BitVec.ofNat_mul]
      rfl
    · rw [ix,size]; exact hi
    · intro j hj; rw [e.flat,e.flat]
    · intro j hj; rw [e.flat]; exact e.stack _ (e.slot _ out _ ⟨j,hj,rfl⟩)
    · rintro x (rfl | rfl | rfl | rfl | rfl)
      · exact e.slotApart (i:=144) (j:=152) (by decide) (by decide) (by decide) (by decide) (by decide)
      · exact e.dataApart out field
      · exact e.dataApart out used
      · exact e.dataApart out flags
      · exact e.dataApart out score
  · have data := e.inputs.topic i hi
    have u0 : a.used p t = (c.a.q.topic i).used := (h.input e used).trans data.used
    have fl : a.flags p t = (c.a.q.topic i).flags := (h.input e flags).trans data.flags
    have sc : a.scoring p t = c.a.q.scoring := (h.input e score).trans e.inputs.scoring
    rw [Params.RISCV64.Call.result,Params.result,start,ix,u0,fl,sc]

end Libp2p.PeerScore.RISCV64
