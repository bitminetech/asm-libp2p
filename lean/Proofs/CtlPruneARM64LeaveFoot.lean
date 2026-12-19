import Proofs.CtlPruneARM64Invoke
import Models.CtlPruneARM64Leave

namespace Libp2p.CtlPrune.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

variable {c : Call} {s t u : State} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 22000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {pos i : Nat}

theorem nestedStack (h : c.nested x) : c.stackBytes x := covers.within h (by decide)

theorem shield (e : Boundary c s) (k : savedSlot c x) (hx : covers x 8 y) :
    ¬(c.nested y ∨ c.a.writes y) := by
  rintro (hn|hw)
  · exact e.splitStack y (savedFrame k hx) hn
  · exact e.stackApart _ (e.slot x (savedLocal k) y hx) (Args.writesData hw)

theorem frameAt (h : Removing c s t pos i) :
    MeshRemove.ARM64.frame t = c.frame-32 := by
  simp [MeshRemove.ARM64.frame,h.stack,BitVec.sub_eq_add_neg,BitVec.add_assoc]

theorem removeBytes (h : Removing c s t pos i) (found : CtlPrune.target c.a.q = some i)
    (active : joined (c.a.q.row i)) (w : MeshRemove.ARM64.owned t x) :
    c.nested x ∨ c.a.writes x := by
  rcases w with localmem|edits
  · unfold MeshRemove.ARM64.localBytes at localmem
    rw [frameAt h] at localmem
    obtain ⟨j,eq⟩ := localmem
    exact .inl ⟨j.val,by have := j.isLt;omega,eq⟩
  · refine .inr ⟨i,found,.inr ⟨active,?_⟩⟩
    have cell : MeshRemove.ARM64.ptr t = c.a.cell i := h.cell
    have topic : MeshRemove.ARM64.arg t = c.a.topic i := h.topic
    rw [MeshRemove.ARM64.edits,MeshRemove.ARM64.count,MeshRemove.ARM64.failure,cell,topic] at edits
    rcases edits with ⟨j,eq⟩|⟨j,eq⟩|⟨j,eq⟩
    · exact .inl ⟨j.val,j.isLt,eq⟩
    · exact .inr (.inl ⟨j.val,j.isLt,eq⟩)
    · exact .inr (.inr ⟨j.val,j.isLt,eq⟩)

end Libp2p.CtlPrune.ARM64
