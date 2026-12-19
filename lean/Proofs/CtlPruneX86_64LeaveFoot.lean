import Proofs.CtlPruneX86_64Invoke
import Models.CtlPruneX86_64Leave

namespace Libp2p.CtlPrune.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)

variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 22000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {pos i : Nat}

theorem nestedStack (h : c.nested x) : c.stackBytes x := covers.within h (by decide)

theorem shield (e : Boundary rights c s) (k : savedSlot c x) (hx : covers x 8 y) :
    ¬(c.nested y ∨ c.a.writes y) := by
  rintro (hn|hw)
  · exact e.splitStack y (savedFrame k hx) hn
  · exact e.stackApart _ (e.slot x (savedLocal k) y hx) (Args.writesData hw)

theorem frameAt (h : Removing c s t pos i) :
    MeshRemove.X86_64.frame t = c.frame-40 := by
  simp [MeshRemove.X86_64.frame,h.stack,BitVec.sub_eq_add_neg,BitVec.add_assoc]

theorem removeBytes (h : Removing c s t pos i) (found : CtlPrune.target c.a.q = some i)
    (active : joined (c.a.q.row i)) (w : MeshRemove.X86_64.owned t x) :
    c.nested x ∨ c.a.writes x := by
  rcases w with localmem|edits
  · unfold MeshRemove.X86_64.localBytes at localmem
    rw [frameAt h] at localmem
    obtain ⟨j,eq⟩ := localmem
    exact .inl ⟨j.val,by have := j.isLt;omega,eq⟩
  · refine .inr ⟨i,found,.inr ⟨active,?_⟩⟩
    have cell : MeshRemove.X86_64.ptr t = c.a.cell i := h.cell
    have topic : MeshRemove.X86_64.arg t = c.a.topic i := h.topic
    rw [MeshRemove.X86_64.edits,MeshRemove.X86_64.count,MeshRemove.X86_64.failure,cell,topic] at edits
    rcases edits with ⟨j,eq⟩|⟨j,eq⟩|⟨j,eq⟩
    · exact .inl ⟨j.val,j.isLt,eq⟩
    · exact .inr (.inl ⟨j.val,j.isLt,eq⟩)
    · exact .inr (.inr ⟨j.val,j.isLt,eq⟩)

end Libp2p.CtlPrune.X86_64
