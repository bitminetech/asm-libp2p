import Proofs.GossipPeerDownX86_64Plan
namespace Libp2p.GossipPeerDown.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable)
open MeshRemove.X86_64 (thenWrite widen unchanged)
variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Mem} {x y : Word}
set_option maxRecDepth 18000
set_option maxHeartbeats 500000
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1100000


variable {cell topic count : Word} {row : Row} {plan : Plan}

theorem leave (e : Boundary rights c s) (ok : Uniform c plan)
    (h : At c s t (c.base+95))
    (slots : Slots c s t.mem cell topic count) (cc : ptr t = cell) (tt : arg t = topic)
    (occ : c.a.atRow cell topic row) (fields : Fields c.a (peek t.mem) cell topic row)
    (on : active row) :
    ∃ u, Leave rights c plan cell topic row t u ∧ At c s u (c.base+129) ∧
      Slots c s u.mem cell topic count ∧ ptr u = cell ∧ arg u = topic ∧
      agrees c.a (peek u.mem) (removed .x86_64 cell topic row (peek t.mem)) ∧
      u.mxcsr = rowFlags (t.mxcsr) row ∧ Nested c plan cell topic row ∧
      ∀ other v, Leave rights c other cell topic row t v → v = u := by
  by_cases yes : joined row
  · obtain ⟨a,r1,h1,m1,f1,c1,t1⟩ := insideMesh e h occ fields cc tt yes
    have inputs : Fields c.a (peek a.mem) cell topic row := by rw [m1]; exact fields
    have slots1 : Slots c s a.mem cell topic count := m1.symm ▸ slots

    obtain ⟨b,v,r2,child,h2,slots2,post,fp,x,y,g,k,stk⟩ :=
      called e h1 slots1 c1 t1 occ inputs on yes
    have tr := ok cell topic row b ⟨x,y,g,k,stk⟩
    obtain ⟨u,r3,h3,m3,f3,c3,t3⟩ := reloaded e h2 slots2
    refine ⟨u,?_,h3,m3.symm ▸ slots2,c3,t3,?_,?_,?_,?_⟩
    · simp only [Leave,if_pos yes]
      exact ⟨b,v,r1.append r2,child,tr,r3⟩
    · rw [m3,← m1]
      exact post
    · simp only [rowFlags,if_pos on,if_pos yes,f3,fp,f1,flagsAfter]
    · intro _ _
      rw [← tr]
      exact MeshRemove.X86_64.bound _ _ _
    · intro other out alt
      simp only [Leave,if_pos yes] at alt
      obtain ⟨w,x,front,body,_,back⟩ := alt
      have same := segment_unique front (r1.append r2) rfl
      subst w
      have ends := MeshRemove.X86_64.unique body child
      subst x
      exact segment_unique back r3 rfl
  · have no : row.leave.departure.member &&& 2#64 = 0 := Classical.byContradiction yes
    obtain ⟨u,r1,h1,m1,f1,c1,t1⟩ := outsideMesh e h occ fields cc tt no
    refine ⟨u,?_,h1,m1.symm ▸ slots,c1,t1,?_,?_,?_,?_⟩
    · simpa only [Leave,if_neg yes] using r1
    · simp only [removed,if_neg yes,m1]
      exact fun _ _ => rfl
    · simp only [rowFlags,if_pos on,if_neg yes,f1]
    · exact fun _ j => False.elim (yes j)
    · intro other out alt
      simp only [Leave,if_neg yes] at alt
      exact segment_unique alt r1 rfl

end Libp2p.GossipPeerDown.X86_64
