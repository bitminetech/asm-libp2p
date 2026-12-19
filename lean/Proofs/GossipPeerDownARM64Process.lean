import Proofs.GossipPeerDownARM64Leave
namespace Libp2p.GossipPeerDown.ARM64
open Arm64
open PeerRelease.ARM64 (Access Observation Contains)
open VarintLength.ARM64 (ambient)
open PeerEvict.ARM64 (Stable)
open MeshRemove.ARM64 (thenWrite widen unchanged)
variable {c : Call} {s t u : State} {m n : Memory} {x y : Word}
set_option maxRecDepth 18000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1100000


variable {cell topic count : Word} {row : Row} {plan : Plan}

theorem process (e : Boundary c s) (ok : Uniform c plan)
    (h : At c s t (c.base+52))
    (slots : Slots c s t.mem cell topic count) (nz : count ≠ 0)
    (occ : c.a.atRow cell topic row) (fields : Fields c.a (peek t.mem) cell topic row) :
    ∃ a u, Segment c.base t (testCount c ++ testUsed c topic) a ∧
      Body c plan cell topic row a u ∧ At c s u (c.base+172) ∧
      Slots c s u.mem cell topic count ∧ ptr u = cell ∧ arg u = topic ∧
      agrees c.a (peek u.mem) (update .arm64 writeView cell topic row (peek t.mem)) ∧
      u.fpsr = rowFlags (t.fpsr) row ∧ Nested c plan cell topic row ∧
      ∀ other v, Body c other cell topic row a v → v = u := by
  obtain ⟨b,r1,h1,m1,f1⟩ := more e h slots nz
  have inputs : Fields c.a (peek b.mem) cell topic row := by rw [m1]; exact fields
  have slots1 : Slots c s b.mem cell topic count := m1.symm ▸ slots
  by_cases on : active row
  · obtain ⟨a,r2,h2,m2,f2,c2,t2⟩ := occupied e h1 slots1 occ inputs on
    have fields2 : Fields c.a (peek a.mem) cell topic row := by rw [m2]; exact inputs
    have slots2 : Slots c s a.mem cell topic count := m2.symm ▸ slots1
    obtain ⟨v,body,h3,slots3,c3,t3,post,fp,inner,unique⟩ :=
      leave e ok h2 slots2 c2 t2 occ fields2 on
    have data := before_clear .arm64 e.geometry occ fields2 post
    obtain ⟨u,run,h4,m4,f4,c4,t4⟩ := counted e h3 c3 t3 occ data

    have dd : Stable (changed c) v.mem u.mem := by rw [m4]; exact finishDelta occ
    refine ⟨a,u,r1.append r2,?_,h4,slotFrame e dd slots3,c4,t4,?_,by rw [f4,fp,f2,f1],inner,?_⟩
    · simp only [Body,if_pos on]
      exact ⟨v,body,run⟩
    · rw [finish_after _ _ _ _ _ on,m4,← (m2.trans m1)]
      exact (writes e).finish occ post
    · intro other out alt
      simp only [Body,if_pos on] at alt
      obtain ⟨x,hx,last⟩ := alt
      have same := unique other x hx
      subst x
      exact segment_unique last run rfl
  · have no : row.leave.departure.used = 0 := Classical.byContradiction on
    obtain ⟨u,r2,h2,m2,f2,c2,t2⟩ := unused e h1 slots1 occ inputs no
    refine ⟨u,u,r1.append r2,?_,h2,m2.symm ▸ slots1,c2,t2,?_,?_,?_,?_⟩
    · simp only [Body,if_neg on]
    · simp only [update,if_neg on,(m2.trans m1)]
      exact fun _ _ => rfl
    · simp only [rowFlags,if_neg on,f2,f1]
    · exact fun live => False.elim (on live)
    · intro other out alt
      simp only [Body,if_neg on] at alt
      exact alt.symm

end Libp2p.GossipPeerDown.ARM64
