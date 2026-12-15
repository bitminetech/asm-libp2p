import Proofs.HeapFreeARM64Top
import Proofs.HeapFreeARM64Probe
import Proofs.HeapFreeARM64Detach00
import Proofs.HeapFreeARM64Detach01
import Proofs.HeapFreeARM64Detach10
import Proofs.HeapFreeARM64Detach11
import Proofs.HeapFreeARM64Insert0
import Proofs.HeapFreeARM64Insert1

namespace Libp2p.HeapFree.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable)
open VarintLength.ARM64 (ambient)
set_option maxRecDepth 16000
set_option maxHeartbeats 10000000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {k : Block} {r : Chain} {m n : Memory}

theorem checkDetach (e : CallBoundary b s q) (h : Loop b s t q k 100)
    (fit : k.InHeap q) (l : Linked q k.order k.buddy)
    (hd : Holds t.mem.read64 (ptr s) (joinFields q k))
    (buddy : t.readReg64 .x8 = word k.buddy)
    (addressOf : t.readReg64 .x9 = ptr s+word (q.start+k.buddy)) :
    ∃ u, Checked b s q t (detach b (ptr s) q k ++ adjust b (ptr s) q k ++ promote b) u ∧
      Loop b s u q k.parent 68 ∧ u.mem = applyEdits Memory.write64 (ptr s) t.mem (unlink q k) := by
  cases hp : q.prev k.buddy <;> cases hn : q.next k.buddy
  · exact runDetach00 e h fit l hd buddy addressOf hp hn
  · exact runDetach01 e h fit l hd buddy addressOf hp hn
  · exact runDetach10 e h fit l hd buddy addressOf hp hn
  exact runDetach11 e h fit l hd buddy addressOf hp hn

theorem checkInsert (e : CallBoundary b s q) (h : Loop b s t q k 176)
    (l : Layout q (.stop k)) (old : t.mem.read64 (ptr s+word (head k.order)) = link (q.first k.order))
    (tag : t.readReg64 .x13 = freeTag k.order) :
    ∃ u, Checked b s q t (prepend b (ptr s) q k ++ attach b (ptr s) q k) u ∧
      Ready b s u q 220 ∧ u.mem = applyEdits Memory.write64 (ptr s) t.mem (insert q k) := by
  cases hn : q.first k.order
  · exact runInsert0 e h l old tag hn
  exact runInsert1 e h l old tag hn

theorem checkWalk (e : CallBoundary b s q) (h : Loop b s t q k 68) (max : Maximal q k r)
    (l : Layout q r) (reads : Holds t.mem.read64 (ptr s) (fields q r)) :
    ∃ u, Checked b s q t (walk b (ptr s) q r) u ∧ Ready b s u q 220 ∧
      u.mem = applyEdits Memory.write64 (ptr s) t.mem (edits q r) := by
  induction max generalizing t with
  | @stop k closed =>
    obtain ⟨u,run,atU,tag,mem⟩ := checkTop e h l.1
    have old := reads.append.2.cons.1
    rw [←mem] at old
    by_cases eq : k.order = q.top
    · rw [if_pos eq] at atU
      obtain ⟨w,tail,ready,endMem⟩ := checkInsert e atU l old tag
      refine ⟨w,?_,ready,?_⟩
      · simpa only [walk,if_pos eq,List.append_nil,List.append_assoc] using run.append tail
      rw [edits,endMem,mem]
    rw [if_neg eq] at atU
    have miss : q.tag k.buddy ≠ freeTag k.order :=
      fun a => closed ⟨Nat.lt_of_le_of_ne l.1.2.1 eq,a⟩
    have field := reads.append.1
    rw [if_neg eq,←mem] at field
    obtain ⟨v,pr,atV,tag',_,_,mv⟩ := checkProbe e atU tag (l.2.1 eq) field.cons.1
    rw [if_neg miss] at atV
    rw [←mv] at old
    obtain ⟨w,tail,ready,endMem⟩ := checkInsert e atV l old tag'
    refine ⟨w,?_,ready,?_⟩
    · simpa only [walk,if_neg eq,List.append_assoc] using (run.append pr).append tail
    rw [edits,endMem,mv,mem]
  | @join k rest free parent ih =>
    obtain ⟨u,run,atU,tag,mem⟩ := checkTop e h l.1
    rw [if_neg (Nat.ne_of_lt free.1)] at atU
    have f := reads.append.1
    rw [←mem] at f
    obtain ⟨v,pr,atV,_,buddy,addr,mv⟩ := checkProbe e atU tag (inside l.2.1.1) f.cons.1
    rw [if_pos free.2] at atV
    rw [←mv] at f
    obtain ⟨w,det,atW,mw⟩ := checkDetach e atV l.1 l.2.1 f buddy addr
    rw [mv,mem] at mw
    have hd := afterJoin e.valid (law e.valid _) l reads
    rw [←mw] at hd
    obtain ⟨z,tail,ready,endMem⟩ := ih atW l.2.2.2 hd
    refine ⟨z,?_,ready,?_⟩
    · simpa only [walk,List.append_assoc] using ((run.append pr).append det).append tail
    rw [endMem,mw,edits]
    simp only [applyEdits,List.foldl_append]

end Libp2p.HeapFree.ARM64
