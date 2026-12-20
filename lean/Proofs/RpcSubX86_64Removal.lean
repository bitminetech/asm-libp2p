import Proofs.RpcSubX86_64Invoke2
import Models.RpcSubX86_64Leave
import Proofs.MeshRemoveX86_64Equal
import Proofs.RpcSubRow

namespace Libp2p.RpcSub.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)

variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false

variable {i : Nat}

theorem removeStack (h : covers (c.frame-40) 40 x) : c.nested x := by
  apply covers.slice (i:=4056) (n:=40) _ (by decide)
  simpa [word,BitVec.sub_eq_add_neg,BitVec.add_assoc] using h

theorem frameAt (h : RemoveSite c (c.a.sub i) (c.a.topic i) t) :
    MeshRemove.X86_64.frame t = c.frame-40 := by
  simp [MeshRemove.X86_64.frame,h.stack,BitVec.sub_eq_add_neg,BitVec.add_assoc]

theorem removeBytes (h : RemoveSite c (c.a.sub i) (c.a.topic i) t) (r : Row c.a i) (w : MeshRemove.X86_64.owned t x) :
    c.nested x ∨ c.a.writes x := by
  rcases w with localmem|edits
  · unfold MeshRemove.X86_64.localBytes at localmem
    rw [frameAt h] at localmem
    obtain ⟨j,eq⟩ := localmem
    exact .inl (removeStack ⟨j.val,by have := j.isLt;omega,eq⟩)
  · have cell : MeshRemove.X86_64.ptr t = c.a.sub i := h.state
    have topic : MeshRemove.X86_64.arg t = c.a.topic i := h.request
    rw [MeshRemove.X86_64.edits,MeshRemove.X86_64.count,MeshRemove.X86_64.failure,cell,topic] at edits
    rcases edits with ⟨j,eq⟩|⟨j,eq⟩|⟨j,eq⟩
    · exact .inr (.inl (r.cell _ (covers.slice (i:=40) (n:=8) ⟨j.val,j.isLt,eq⟩ (by decide))))
    · exact .inr (r.editCell _ ⟨j.val,j.isLt,eq⟩)
    · exact .inr (r.edit 288 (by decide) _ ⟨j.val,j.isLt,eq⟩)

theorem beforeRemoval (e : Boundary rights c s) (h : RemoveSite c (c.a.sub i) (c.a.topic i) t) :
    Untouched c.a (view t.mem) (view (MeshRemove.X86_64.spills c.remove t)) := by
  have keep (m : Arm64.Memory) (v : Word) (j : Nat) (fit : j+8 ≤ 40) :
      Untouched c.a m (m.write64 (c.frame-40+word j) v) := by
    intro x hx
    exact Except.store _ _ _ _ (fun inc => e.stackApart _ (nestedStack (removeStack (covers.slice inc fit))) hx)
  have start (m : Arm64.Memory) (v : Word) :
      Untouched c.a m (m.write64 (c.frame-40) v) := by
    simpa [word] using keep m v 0 (by decide)
  simp only [MeshRemove.X86_64.spills,frameAt h,show MeshRemove.X86_64.write = poke from rfl,writeView]
  exact ((keep _ _ 8 (by decide)).trans (keep _ _ 16 (by decide))).trans (start _ _)

theorem afterRemoval (e : Boundary rights c s) (h : RemoveSite c (c.a.sub i) (c.a.topic i) t)
    (post : u.mem = MeshRemove.X86_64.result c.remove t (c.a.q.membership i)) :
    Untouched c.a (MeshRemove.update .x86_64 (c.a.q.membership i) Arm64.Memory.write64 (c.a.sub i) (c.a.topic i) (view t.mem)) (view u.mem) := by
  have done := (beforeRemoval e h).meshUpdate .x86_64 (c.a.q.membership i) (c.a.sub i) (c.a.topic i)
  have cell : MeshRemove.X86_64.ptr t = c.a.sub i := h.state
  have topic : MeshRemove.X86_64.arg t = c.a.topic i := h.request
  rw [post,MeshRemove.X86_64.result,cell,topic]
  suffices eq : view (MeshRemove.update .x86_64 (c.a.q.membership i) MeshRemove.X86_64.write
      (c.a.sub i) (c.a.topic i) (MeshRemove.X86_64.spills c.remove t)) =
      MeshRemove.update .x86_64 (c.a.q.membership i) Arm64.Memory.write64
      (c.a.sub i) (c.a.topic i) (view (MeshRemove.X86_64.spills c.remove t)) by rw [eq]; exact done
  simp only [MeshRemove.update,ScoreMeshLeave.applyUpdate,show MeshRemove.X86_64.write = poke from rfl]
  split <;> simp only [writeView]

end Libp2p.RpcSub.X86_64
