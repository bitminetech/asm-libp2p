import Proofs.GossipPeerDownARM64Counters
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
set_option maxHeartbeats 6000000

variable {cell topic count : Word} {row : Row}

theorem finishDelta (occ : c.a.atRow cell topic row) :
    Stable (changed c) m (finishRow poke cell topic row m) := by
  have step {n : Memory} (d : Stable (changed c) m n) (x v : Word)
      (w : rowWrite cell topic x) : Stable (changed c) m (poke n x v) := by
    apply d.word
    rintro b ⟨j,hj⟩
    exact .inr ⟨x,Args.changing occ w,j.val,j.isLt,hj⟩
  have d1 := step (unchanged m (changed c)) (topic+312) (peers row) (by simp [rowWrite])
  have d2 := step d1 (topic+296) (fanout row) (by simp [rowWrite])
  have d3 := step d2 cell 0 (by simp [rowWrite])
  unfold finishRow
  split
  · exact step d3 topic 0 (by simp [rowWrite])
  · exact d3

theorem counted (e : Boundary c s)
    (h : At c s t (c.base+100))
    (cellAt : ptr t = cell) (topicAt : arg t = topic)
    (occ : c.a.atRow cell topic row) (fields : BeforeClear (peek t.mem) cell topic row) :
    ∃ u, Segment c.base t (countEvents c cell topic ++ if released row then release c topic else []) u ∧
      At c s u (c.base+172) ∧
      u.mem = finishRow poke cell topic row t.mem ∧ u.fpsr = t.fpsr ∧
      ptr u = cell ∧ arg u = topic := by
  have d := (e.geometry.layout _ _ _ occ).toBuffers.topicApart
  have cf := (e.geometry.layout _ _ _ occ).toBuffers.cellFits
  have tf := (e.geometry.layout _ _ _ occ).toBuffers.topicFits
  have n8 : topic+8 ≠ cell := by bv_omega
  have n288 : topic+288 ≠ cell := by bv_omega
  have wr := (writes e).atData
  have keep (m : Memory) (x y v : Word) (w : rowWrite cell topic x)
      (k : rowWord cell topic y) (ne : y ≠ x) : peek (poke m x v) y = peek m y :=
    (wr m x v (Args.changing occ w) y (Args.containsRow occ k)).trans (if_neg ne)
  obtain ⟨b,r1,h1,m1,f1,c1,t1,mb,p1⟩ := removeSubscriber e h cellAt topicAt occ fields.member fields.peers
  have fan : peek b.mem (topic+296) = row.fanout := by
    rw [m1,keep _ _ _ _ (by simp [rowWrite]) (by simp [rowWord,topicWord]) (by bv_omega)]
    exact fields.fanout
  obtain ⟨a,r2,h2,m2,f2,c2,t2,p2,fan2⟩ := removeFanout e h1 c1 t1 occ mb p1 fan
  have still (y : Word) (k : rowWord cell topic y) (nc : y ≠ cell)
      (n1 : y ≠ topic+296) (n2 : y ≠ topic+312) : peek a.mem y = peek t.mem y := by
    rw [m2,m1,keep _ _ _ _ (by simp [rowWrite]) k nc,
      keep _ _ _ _ (by simp [rowWrite]) k n1,keep _ _ _ _ (by simp [rowWrite]) k n2]
  have flags := (still _ (by simp [rowWord,topicWord]) n8 (by bv_omega) (by bv_omega)).trans fields.flags
  have meshAt := (still _ (by simp [rowWord,topicWord]) n288 (by bv_omega) (by bv_omega)).trans fields.mesh
  have gate := TopicTidy.gate row.leave.departure.flags (peers row) (mesh row) (fanout row)
  by_cases rel : released row
  · obtain ⟨b',r3,h3,m3,f3,c3,t3⟩ := tidy e h2 c2 t2 occ flags meshAt p2 fan2 (gate.mpr rel)
    obtain ⟨a',r4,h4,m4,f4,c4,t4⟩ := clearUsed e h3 c3 t3 occ
    simp only [finishRow,if_pos rel]
    exact ⟨a',(((r1.append r2).append r3).append r4),h4,by rw [m4,m3,m2,m1],by rw [f4,f3,f2,f1],c4,t4⟩
  · obtain ⟨b',r3,h3,m3,f3,c3,t3⟩ := retain e h2 c2 t2 occ flags meshAt p2 fan2 (mt gate.mp rel)
    simp only [finishRow,if_neg rel,List.append_nil]
    exact ⟨b',(r1.append r2).append r3,h3,by rw [m3,m2,m1],by rw [f3,f2,f1],c3,t3⟩

end Libp2p.GossipPeerDown.ARM64
