import Proofs.RpcSubARM64Invoke2
import Models.RpcSubARM64Leave
import Proofs.MeshRemoveARM64Equal
import Proofs.RpcSubRow

namespace Libp2p.RpcSub.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

variable {c : Call} {s t u : State} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false

variable {i : Nat}

theorem removeStack (h : covers (c.frame-32) 32 x) : c.nested x := by
  apply covers.slice (i:=4064) (n:=32) _ (by decide)
  simpa [word,BitVec.sub_eq_add_neg,BitVec.add_assoc] using h

theorem frameAt (h : RemoveSite c (c.a.sub i) (c.a.topic i) t) :
    MeshRemove.ARM64.frame t = c.frame-32 := by
  simp [MeshRemove.ARM64.frame,h.stack,BitVec.sub_eq_add_neg,BitVec.add_assoc]

theorem removeBytes (h : RemoveSite c (c.a.sub i) (c.a.topic i) t) (r : Row c.a i) (w : MeshRemove.ARM64.owned t x) :
    c.nested x ∨ c.a.writes x := by
  rcases w with localmem|edits
  · unfold MeshRemove.ARM64.localBytes at localmem
    rw [frameAt h] at localmem
    obtain ⟨j,eq⟩ := localmem
    exact .inl (removeStack ⟨j.val,by have := j.isLt;omega,eq⟩)
  · have cell : MeshRemove.ARM64.ptr t = c.a.sub i := h.state
    have topic : MeshRemove.ARM64.arg t = c.a.topic i := h.request
    rw [MeshRemove.ARM64.edits,MeshRemove.ARM64.count,MeshRemove.ARM64.failure,cell,topic] at edits
    rcases edits with ⟨j,eq⟩|⟨j,eq⟩|⟨j,eq⟩
    · exact .inr (.inl (r.cell _ (covers.slice (i:=40) (n:=8) ⟨j.val,j.isLt,eq⟩ (by decide))))
    · exact .inr (r.editCell _ ⟨j.val,j.isLt,eq⟩)
    · exact .inr (r.edit 288 (by decide) _ ⟨j.val,j.isLt,eq⟩)

theorem beforeRemoval (e : Boundary c s) (h : RemoveSite c (c.a.sub i) (c.a.topic i) t) :
    Untouched c.a t.mem (MeshRemove.ARM64.spills t) := by
  have keep (m : Arm64.Memory) (v : Word) (j : Nat) (fit : j+8 ≤ 32) :
      Untouched c.a m (m.write64 (c.frame-32+word j) v) := by
    intro x hx
    exact Except.store _ _ _ _ (fun inc => e.stackApart _ (nestedStack (removeStack (covers.slice inc fit))) hx)
  have start (m : Arm64.Memory) (v : Word) :
      Untouched c.a m (m.write64 (c.frame-32) v) := by
    simpa [word] using keep m v 0 (by decide)
  simp only [MeshRemove.ARM64.spills,frameAt h]
  exact (((start _ _).trans (keep _ _ 8 (by decide))).trans
    (keep _ _ 16 (by decide))).trans (keep _ _ 24 (by decide))

theorem afterRemoval (e : Boundary c s) (h : RemoveSite c (c.a.sub i) (c.a.topic i) t)
    (post : u.mem = MeshRemove.ARM64.result t (c.a.q.membership i)) :
    Untouched c.a (MeshRemove.update .arm64 (c.a.q.membership i) Arm64.Memory.write64 (c.a.sub i) (c.a.topic i) t.mem) u.mem := by
  have done := (beforeRemoval e h).meshUpdate .arm64 (c.a.q.membership i) (c.a.sub i) (c.a.topic i)
  have cell : MeshRemove.ARM64.ptr t = c.a.sub i := h.state
  have topic : MeshRemove.ARM64.arg t = c.a.topic i := h.request
  rw [post,MeshRemove.ARM64.result,cell,topic]
  exact done

end Libp2p.RpcSub.ARM64
