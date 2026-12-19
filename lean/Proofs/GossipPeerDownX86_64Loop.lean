import Proofs.GossipPeerDownX86_64Process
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

theorem loop (e : Boundary rights c s) (ok : Uniform c plan)
    (rs : List Row) (loc : Suffix c.a.cell c.a.topic c.a.q.rows cell topic rs)
    (h : At c s t (c.base+63))
    (slots : Slots c s t.mem cell topic (word rs.length))
    (pending : Pending c.a (peek t.mem) cell topic rs) :
    ∃ u, Scan rights c plan cell topic rs t u ∧ ScoreMeshLeave.X86_64.ABI s u ∧ u.regs.rax = 0 ∧
      Stable c.owned s.mem u.mem ∧ agrees c.a (peek u.mem) (visit .x86_64 writeView cell topic rs (peek t.mem)) ∧
      u.mxcsr = rs.foldl rowFlags (t.mxcsr) ∧ NestedAll c plan cell topic rs ∧
      ∀ other v, Scan rights c other cell topic rs t v → v = u := by
  induction rs generalizing cell topic t with
  | nil =>
    obtain ⟨a,r1,h1,m1,f1⟩ := empty e h slots rfl
    obtain ⟨u,r2,abi,z,m2,f2⟩ := finish e h1 (m1.symm ▸ slots : Slots c s a.mem cell topic (word ([] : List Row).length))
    refine ⟨u,r1.append r2,abi,z,?_,?_,f2.trans f1,True.intro,?_⟩
    · rw [m2]; exact h1.stable
    · rw [visit,(m2.trans m1)]
      exact fun _ _ => rfl
    · intro other out alt
      rw [Scan] at alt
      exact segment_unique alt (r1.append r2) rfl
  | cons row rs ih =>
    have occ : c.a.atRow cell topic row := ⟨rs,loc⟩
    obtain ⟨nz,dec⟩ := remainingCount loc e.geometry
    obtain ⟨a,b,pre,body,h1,slots1,cc,tt,post,f1,inner,unique⟩ :=
      process e ok h slots nz occ (pending _ _ _ _ (.here _ _ _))
    obtain ⟨w,last,h2,m2,f2⟩ := advanced e h1 cc tt slots1

    have dw : Stable c.stackBytes b.mem w.mem := by
      rw [m2]; exact advancing e _ _ _
    have slots2 := advancedSlots e slots1
    rw [← m2] at slots2
    have time : peek w.mem c.a.time = peek t.mem c.a.time :=
      (inputKept e h2.stable (.inr (.inl rfl))).trans (inputKept e h.stable (.inr (.inl rfl))).symm
    rw [dec] at slots2
    have updated := (keepData e dw).trans post
    have tail := tail_inputs e.geometry loc pending .x86_64 time (scoring_kept _ e.geometry occ updated) updated
    obtain ⟨u,rest,abi,z,stable,done,fp,all,uniq⟩ := ih loc.next h2 slots2 tail
    refine ⟨u,?_,abi,z,stable,?_,?_,?_,?_⟩
    · rw [Scan]
      exact ⟨w,⟨a,b,pre,body,last⟩,rest⟩
    · rw [visit]
      exact done.trans (visit_agrees .x86_64 loc.next updated)
    · rw [fp,f2,f1,List.foldl_cons]
    · exact ⟨inner,all⟩
    · intro other out alt
      rw [Scan] at alt
      obtain ⟨w',⟨a',b',pre',body',last'⟩,rest'⟩ := alt
      have eqA := segment_unique pre' pre rfl
      subst a'
      have eqB := unique other b' body'
      subst b'
      have eqW := segment_unique last' last rfl
      subst w'
      exact uniq other out rest'

end Libp2p.GossipPeerDown.X86_64
