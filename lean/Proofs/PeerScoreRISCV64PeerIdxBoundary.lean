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



theorem indexBoundary (e : Boundary c p s) (lib : Linked c p s) (st : Stable p s t)
    (h : Same c p s t)
    (input : loadWord p t (c.frame + 128) = word (PeerAt.slotOffset c.a.peers c.a.index)) :
    PeerIdx.RISCV64.Boundary (c.indexCall) p t ∧
      (c.indexCall).result p t = (word c.a.index) := by
  let a := c.indexCall
  have out : c.localWord a.output := c.localAt 136 (by decide) (by decide)
  have localIn : c.localWord a.input := c.localAt 128 (by decide) (by decide)

  have start : (a.start p t).toNat = c.a.peers := h.peers e
  have size : a.count p t = c.a.q.entries.length := by
    change (loadWord p t (c.a.state + 1328 + 8)).toNat = _
    rw [BitVec.add_assoc]
    exact h.peerCount e
  have field : c.a.readable a.tableField 8 := e.geometry.headerRead (k:=1328) (by decide)
  have offset : (a.inputOffset p t).toNat = PeerAt.slotOffset c.a.peers c.a.index := by
    have fit := e.geometry.peerSlot.1
    have range := e.geometry.stateRange
    exact (congrArg BitVec.toNat input).trans (wordExact _ (by omega))

  have access : ∀ x, PeerIdx.RISCV64.Readable a x → c.access x 8 := by
    rintro x (rfl | rfl)
    · exact .inl ⟨rfl,localIn⟩
    · exact .inr field
  change PeerIdx.RISCV64.Boundary a p t ∧ a.result p t = _
  constructor
  · refine ⟨?_,h.size e,?_,lib.index.valid,e.stateRange,lib.readable,
      e.stackRange (i:=128) (n:=8) (by decide),e.stackRange (i:=136) (n:=8) (by decide),lib.index.even,
      lib.index.returnEven,lib.indexOutside,e.geometry.stateAligned,e.slotAligned 128 (by decide),
      e.slotAligned 136 (by decide),fun _ h' => e.commonProfile (st.index h'),
      fun _ h' => lib.index.fetch _ (st.index h'),
      fun _ h' x r => e.read _ (st.index h') _ _ (access x r),
      fun _ h' x r => e.readUnmasked _ (st.index h') _ _ (access x r),
      fun _ h' => e.dataProfile _ (st.index h'),
      fun _ h' => e.write _ (st.index h') _ (.inl out),?_,?_,e.codeApart out lib.index.apart,?_,
      e.stateApart out,e.codeApart out lib.index.link⟩
    · rw [start,size]; exact e.geometry.peers
    · rw [start,size,offset]; exact e.geometry.peerIndex
    · intro j hj; rw [e.flat,e.flat]
    · intro j hj; rw [e.flat]; exact e.stack _ (e.slot _ out _ ⟨j,hj,rfl⟩)
    · rintro x (rfl | rfl)
      · exact e.slotApart (i:=128) (j:=136) (by decide) (by decide) (by decide) (by decide) (by decide)
      · exact e.dataApart out field
  · rw [PeerIdx.RISCV64.Call.result,start,offset,PeerIdx.slotIndex_slotOffset]

end Libp2p.PeerScore.RISCV64
