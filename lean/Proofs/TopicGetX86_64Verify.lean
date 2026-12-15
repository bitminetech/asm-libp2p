import Requirements.TopicGetX86_64Equal
import Proofs.TopicGetX86_64Setup
import Proofs.OnStreamCloseX86_64Ready
import Proofs.PeerEvictX86_64Setup
namespace Libp2p.TopicGet.X86_64
open X86 hiding Region
open Scan.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 65000
set_option maxHeartbeats 9000000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}


theorem allocate (e : Boundary r b s q) (test : search q = sentinel) {i : Nat} {rows : List Entry}
    (cur : Cursor (b+18) s q i t) (remain : i + rows.length = q.entries.length)
    (data : TopicFind.TableAt (s.mem.readSize .q) s.mem.read (record s.regs.rdi q i) rows) :
    ∃ u, Segment r b t (walk b s.regs.rsi (record s.regs.rdi q i) rows) u ∧
      Frame (b+93) s u (index q (free i rows)) ∧
      u.mem = install write s.regs.rdi q s.mem (free i rows) ∧ Stable (owned s q) s.mem u.mem := by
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

theorem prepare (e : Boundary r b s q) (start : Handoff b s q t) :
    ∃ u, Segment r b t (testTrace b ++ (if search q = sentinel then
      missTrace b ++ walk b s.regs.rsi (record s.regs.rdi q 0) q.entries else [])) u ∧
      Frame (b+93) s u (index q (slot q)) ∧
      u.mem = install write s.regs.rdi q s.mem (slot q) ∧ Stable (owned s q) s.mem u.mem := by
  unfold slot
  split
  · rename_i test
    obtain ⟨v,first,cur⟩ := restart e start test
    obtain ⟨u,steps,fr,mem,st⟩ := allocate (rows := q.entries) e test cur (by simp) e.scan.data.2.2.2.2
    rw [← List.append_assoc]
    exact ⟨_,first.append steps,fr,mem,st⟩
  · rename_i test
    obtain ⟨u,steps,fr,mem⟩ := hit e start test
    rw [List.append_nil]
    refine ⟨u,steps,fr,mem,?_⟩
    rw [mem]
    exact initial s q

theorem verified (e : Boundary r b s q) :
    ∃ t, Run r b s t q ∧ Preserved s t ∧ t.regs.rax = status q ∧
      t.mem = result s q ∧ Footprint s t q := by
  obtain ⟨mid,run,start⟩ := handoff e
  obtain ⟨u,steps,fr,mem,st⟩ := prepare e start
  obtain ⟨v,last,abi,value,final,foot⟩ := finish e fr st
  refine ⟨v,⟨mid,run,steps.append last⟩,abi,value,?_,foot⟩
  rw [final,mem]
  rfl


end Libp2p.TopicGet.X86_64
