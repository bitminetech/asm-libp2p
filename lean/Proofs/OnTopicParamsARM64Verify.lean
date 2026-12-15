import Requirements.OnTopicParamsARM64Equal
import Proofs.OnTopicParamsARM64Update
import Proofs.OnStreamCloseARM64Ready
namespace Libp2p.OnTopicParams.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 65000
set_option maxHeartbeats 9000000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}


theorem allocate (e : CallBoundary b s q) (test : search q = sentinel) {i : Nat} {rows : List Entry}
    (cur : Cursor (b+24) s q i t) (remain : i + rows.length = q.entries.length)
    (data : TopicFind.TableAt s.mem.read64 s.mem.read8 (record (ptr s) q i) rows) :
    ∃ u, Segment b t (walk b (arg s) (record (ptr s) q i) rows) u ∧
      Frame (b+104) s u (index q (free i rows)) ∧
      u.mem = install Memory.write64 (ptr s) q s.mem (free i rows) ∧ Stable (owned s q) s.mem u.mem := by
  induction rows generalizing t i with
  | nil =>
    obtain ⟨u,steps,fr,mem⟩ := exhausted e cur (by simpa using remain)
    rw [free,walk]
    refine ⟨u,steps,?_,mem,?_⟩
    · simpa [index,test] using fr
    · rw [mem]
      exact initial s q
  | cons row rows ih =>
    have hi : i < q.entries.length := by simp at remain; omega
    rw [TopicFind.TableAt] at data
    obtain ⟨_,flag,_,tail⟩ := data
    rw [free,walk]
    cases used : row.used with
    | true =>
      rw [if_pos rfl,if_pos rfl]
      obtain ⟨v,next,start⟩ := advance e cur hi (by simpa [used] using flag)
      obtain ⟨u,steps,fr,mem,st⟩ := ih start (by simp at remain; omega)
        (by rw [record,TopicFind.record_next]; exact tail)
      refine ⟨u,?_,fr,mem,st⟩
      rw [record,TopicFind.record_next] at steps
      simpa only [List.append_assoc] using next.append steps
    | false =>
      rw [if_neg (by decide),if_neg (by decide)]
      obtain ⟨v,next,start⟩ := vacant e cur hi (by simpa [used] using flag)
      obtain ⟨w,marked,pre,mem⟩ := mark e hi start
      have stable : Stable (owned s q) s.mem w.mem := by
        rw [mem,header]
        exact markedStable hi
      obtain ⟨u,steps,fr,final,st⟩ := copyAll (j := 0) (n := 55) e hi rfl pre stable
      refine ⟨u,next.append (marked.append steps),fr,?_,st⟩
      rw [final,mem,install]

theorem prepare (e : CallBoundary b s q) (start : Handoff b s q t) :
    ∃ u, Segment b t (testTrace b ++ (if search q = sentinel then
      missTrace b ++ walk b (arg s) (record (ptr s) q 0) q.entries else
      updateTrace b (record (ptr s) q (search q).toNat) ++
        copies b (arg s) (record (ptr s) q (search q).toNat) 38 17)) u ∧
      Frame (b+104) s u (index q (slot q)) ∧
      u.mem = update Memory.write64 (ptr s) q s.mem ∧ Stable (owned s q) s.mem u.mem := by
  by_cases test : search q = sentinel
  · rw [update,if_pos test,slot,if_pos test,if_pos test]
    obtain ⟨v,first,cur⟩ := restart e start test
    obtain ⟨u,steps,fr,mem,st⟩ := allocate (rows := q.entries) e test cur (by simp) e.scan.data.2.2.2.2
    rw [← List.append_assoc]
    exact ⟨_,first.append steps,fr,mem,st⟩
  · rw [update,if_neg test,slot,if_neg test,if_neg test]
    obtain ⟨v,first,fr,mem,hi,dest⟩ := hit e start test
    have idx : word (search q).toNat = search q := by simp [word]
    obtain ⟨w,marked,pre,wmem⟩ := setFlag e hi (by rw [idx]; exact fr) mem dest
    have stable : Stable (owned s q) s.mem w.mem := by
      rw [wmem]
      exact storeStable (initial s q) (available (s := s) hi).2.1 _
    obtain ⟨u,steps,fr,final,st⟩ := copyAll (j := 38) (n := 17) e hi rfl pre stable
    rw [idx] at fr
    refine ⟨u,first.append (marked.append steps),fr,?_,st⟩
    rw [final,wmem,replaceParams]

theorem verified (e : CallBoundary b s q) :
    ∃ t, Run b s t q ∧ Preserved s t ∧ ptr t = status q ∧
      t.mem = result s q ∧ Footprint s t q := by
  obtain ⟨mid,run,start⟩ := handoff e
  obtain ⟨u,steps,fr,mem,st⟩ := prepare e start
  obtain ⟨v,last,abi,value,final,foot⟩ := finish e fr st
  refine ⟨v,⟨mid,run,steps.append last⟩,abi,value,?_,foot⟩
  rw [final,mem]
  rfl


end Libp2p.OnTopicParams.ARM64
