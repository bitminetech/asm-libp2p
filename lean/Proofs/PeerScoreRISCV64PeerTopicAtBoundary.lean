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



theorem pairBoundary (e : Boundary c p s) (lib : Linked c p s) (st : Stable p s t)
    (h : Same c p s t) {i : Nat} (hi : i < c.a.q.topicCount)
    (peer : loadWord p t (c.frame + 144) = word c.a.index)
    (input : loadWord p t (c.frame + 152) = word i) :
    PeerTopicAt.RISCV64.Boundary (c.pairCall) p t ∧
      (c.pairCall).result p t = (word (PeerTopicAt.slotOffset c.a.rows c.a.q.topicCount c.a.index i)) := by
  let a := c.pairCall
  have out : c.localWord a.output := c.localAt 160 (by decide) (by decide)
  have localIn : c.localWord a.input := c.localAt 144 (by decide) (by decide)

  have small : i < 2^64 := by
    have len := e.geometry.topics.countBound
    unfold TopicAt.maxTopics at len
    omega

  have start : (a.start p t).toNat = c.a.rows := h.rows e
  have size : (a.count p t).toNat = c.a.q.topicCount := h.topicCount e
  have peers : a.peerCount p t = c.a.q.entries.length := h.peerCount e
  have px : (a.peerIndex p t).toNat = c.a.index := by
    have len := e.geometry.peers.countBound
    have peerOk := e.geometry.peer
    unfold PeerAt.maxPeers at len
    exact (congrArg BitVec.toNat peer).trans (wordExact _ (by omega))
  have second : a.input + 8 = c.frame + 152 := by
    change c.frame + 144#64 + 8#64 = _
    rw [BitVec.add_assoc]
    rfl
  have ix : (a.topicIndex p t).toNat = i := by
    change (loadWord p t (a.input + 8)).toNat = _
    rw [second]
    exact (congrArg BitVec.toNat input).trans (wordExact _ small)
  have field : c.a.readable a.tableField 8 := e.geometry.headerRead (k:=1360) (by decide)
  have topics : c.a.readable a.topicCountAddress 8 := e.geometry.headerRead (k:=1352) (by decide)
  have localNext : c.localWord (a.input + 8) := by
    rw [second]
    exact c.localAt 152 (by decide) (by decide)

  have access : ∀ x, PeerTopicAt.RISCV64.Readable a x → c.access x 8 := by
    rintro x (rfl | rfl | rfl | rfl)
    · exact .inl ⟨rfl,localIn⟩
    · exact .inl ⟨rfl,localNext⟩
    · exact .inr topics
    · exact .inr field
  change PeerTopicAt.RISCV64.Boundary a p t ∧ a.result p t = _
  constructor
  · refine ⟨?_,h.size e,?_,?_, lib.pair.valid,e.stateRange,lib.readable,
      e.stackRange (i:=144) (n:=16) (by decide),e.stackRange (i:=160) (n:=8) (by decide),lib.pair.even,
      lib.pair.returnEven,lib.pairOutside,e.geometry.stateAligned,e.slotAligned 144 (by decide),
      e.slotAligned 160 (by decide),fun _ h' => e.commonProfile (st.pair h'),
      fun _ h' => lib.pair.fetch _ (st.pair h'),
      fun _ h' x r => e.read _ (st.pair h') _ _ (access x r),
      fun _ h' x r => e.readUnmasked _ (st.pair h') _ _ (access x r),
      fun _ h' => e.dataProfile _ (st.pair h'),
      fun _ h' => e.write _ (st.pair h') _ (.inl out),?_,?_,e.codeApart out lib.pair.apart,?_,
      e.stateApart out,e.codeApart out lib.pair.link⟩
    · rw [start,peers,size]; exact e.geometry.rows
    · rw [px,peers]; exact e.geometry.peer
    · rw [ix,size]; exact hi
    · intro j hj; rw [e.flat,e.flat]
    · intro j hj; rw [e.flat]; exact e.stack _ (e.slot _ out _ ⟨j,hj,rfl⟩)
    · rintro x (rfl | rfl | rfl | rfl)
      · exact e.slotApart (i:=144) (j:=160) (by decide) (by decide) (by decide) (by decide) (by decide)
      · rw [second]
        exact e.slotApart (i:=152) (j:=160) (by decide) (by decide) (by decide) (by decide) (by decide)
      · exact e.dataApart out topics
      · exact e.dataApart out field
  · rw [PeerTopicAt.RISCV64.Call.result,start,size,px,ix]

end Libp2p.PeerScore.RISCV64
