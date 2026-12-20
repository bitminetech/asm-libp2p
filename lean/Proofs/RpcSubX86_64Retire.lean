import Proofs.RpcSubX86_64Detach
import Proofs.RpcSubX86_64Tidy
import Proofs.RpcSubX86_64Branch7
import Proofs.RpcSubX86_64Leave
import Proofs.RpcSubX86_64Join
import Models.RpcSubX86_64Retire
import Proofs.RpcSubDeparture

namespace Libp2p.RpcSub.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)

variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false

variable {pos : Nat} {f : Fields}


theorem tidy (e : Boundary rights c s) (i : Nat) (r : Row c.a i)
    (h : At c s t (c.base+1051)) (data : Payload c.a c.frame (view t.mem) f i)
    (current : Leaving c.a i (view t.mem)) :
    ∃ u, Segment rights c.base t (tidyEvents c i) u ∧ At c s u (c.base+1146) ∧
      (view u.mem) = tidied c.a i (view t.mem) := by
  have fan := r.edit 296 (by decide)
  have cnt := r.edit 312 (by decide)
  obtain ⟨a,ra,ha,ma,a1,a6⟩ := dropFanout e _ _ h data.cell data.row r.editCell.read
    current.memberAt fan.read current.fanout fan r.editCell
  have number : (view a.mem).read64 (c.a.topic i+312) = c.a.q.subscribers i := by
    rw [ma]
    exact (r.skipCell _ _ 312 (by decide)).trans ((readAt _ _ 296 312 _ (by decide)
      (by decide) (by decide)).trans current.peers)
  obtain ⟨d,rd,hd,md,d1,d5,d6⟩ := dropSubscriber e ha a1 a6 cnt.read number cnt
  have left (j : Nat) (le : j+8 ≤ 296) :
      (view d.mem).read64 (c.a.topic i+word j) = (view t.mem).read64 (c.a.topic i+word j) := by
    rw [md,ma]
    exact (readSlot _ _ 312 j _ (by decide) (by omega) (.inr (by omega))).trans
      ((r.skipCell _ _ j (by omega)).trans (readSlot _ _ 296 j _ (by decide) (by omega) (.inr le)))
  obtain ⟨g,rg,hg,mg,g1,g4⟩ := checkUnused e _ _ _ _ hd d1 d5 d6
    (r.edit 8 (by decide)).read ((left 8 (by decide)).trans current.flags)
    (r.edit 288 (by decide)).read ((left 288 (by decide)).trans current.mesh)
  have gate : ((c.a.q.membership i).departure.flags ||| afterMesh c.a.q i ||| afterFanout c.a.q i |||
      (c.a.q.subscribers i-1)) = 0#64 ↔ unused c.a.q i := by
    simp only [BitVec.or_eq_zero_iff,unused,TopicTidy.releases]
    exact ⟨fun ⟨⟨⟨a,b⟩,d⟩,g⟩ => ⟨a,g,b,d⟩, fun ⟨a,g,b,d⟩ => ⟨⟨⟨a,b⟩,d⟩,g⟩⟩
  by_cases empty : unused c.a.q i
  · obtain ⟨w,rw0,hw,mw,w1,w4⟩ := keepRowNo e hg g4 (gate.mpr empty)
    obtain ⟨u,ru,hu,mu⟩ := release e hw (w1.trans g1)
      (w4.trans (g4.trans (gate.mpr empty))) r.edit0
    refine ⟨u,?_,hu,?_⟩
    · rw [tidyEvents,if_pos empty]
      exact (((ra.append rd).append rg).append rw0).append ru
    · rw [mu,mw,mg,md,ma,tidied,if_pos empty];rfl
  obtain ⟨u,ru,hu,mu⟩ := keepRowYes e hg g4 (fun hz => empty (gate.mp hz))
  refine ⟨u,?_,hu,?_⟩
  · rw [tidyEvents,if_neg empty,List.append_nil]
    exact ((ra.append rd).append rg).append ru
  · rw [mu,mg,md,ma,tidied,if_neg empty];rfl

end Libp2p.RpcSub.X86_64
