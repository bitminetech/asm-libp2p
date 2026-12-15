import Proofs.HeapFreeX86_64Top0
import Proofs.HeapFreeX86_64Top1
import Proofs.HeapFreeX86_64Probe0
import Proofs.HeapFreeX86_64Probe1
import Proofs.HeapFreeX86_64Insert0
import Proofs.HeapFreeX86_64Insert1
import Proofs.HeapFreeX86_64Detach00
import Proofs.HeapFreeX86_64Detach01
import Proofs.HeapFreeX86_64Detach10
import Proofs.HeapFreeX86_64Detach11
import Proofs.HeapFreeX86_64Promote

namespace Libp2p.HeapFree.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open PeerEvict.X86_64 (Stable carry zeroCompare)
open VarintPut.X86_64 (Observation Region)
open McSent.X86_64 (shiftLeft shiftFromCL)
set_option maxRecDepth 30000
set_option maxHeartbeats 10000000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request} {k : Block} {m n : Mem}


theorem checkInsert (e : Boundary r b s q) (h : Loop b s t q k 161)
    (l : Layout q (.stop k)) (old : read t.mem (s.regs.rdi+word (head k.order)) = link (q.first k.order)) :
    ∃ u, Checked r b s q t (attach b s.regs.rdi q k) u ∧ Ready b s u q 198 ∧
      u.mem = applyEdits write s.regs.rdi t.mem (insert q k) := by
  cases hn : q.first k.order
  · exact checkInsert0 e h l old hn
  exact checkInsert1 e h l old hn

theorem checkDetach (e : Boundary r b s q) (h : Loop b s t q k 97)
    (fit : k.InHeap q) (l : Linked q k.order k.buddy)
    (hd : Holds (read t.mem) s.regs.rdi (joinFields q k))
    (buddy : t.regs.r11 = word k.buddy) :
    ∃ u, Checked r b s q t (detachOnly b s.regs.rdi q k) u ∧ Loop b s u q k 141 ∧
      u.regs.r11 = word k.buddy ∧ u.mem = applyEdits write s.regs.rdi t.mem (unlink q k) := by
  cases hp : q.prev k.buddy <;> cases hn : q.next k.buddy
  · exact checkDetach00 e h fit l hd buddy hp hn
  · exact checkDetach01 e h fit l hd buddy hp hn
  · exact checkDetach10 e h fit l hd buddy hp hn
  exact checkDetach11 e h fit l hd buddy hp hn

theorem checkWalk {xs : Chain} (e : Boundary r b s q) (h : Loop b s t q k 77)
    (max : Maximal q k xs) (l : Layout q xs) (reads : Holds (read t.mem) s.regs.rdi (fields q xs)) :
    ∃ u, Checked r b s q t (walk b s.regs.rdi q xs) u ∧ Ready b s u q 198 ∧
      u.mem = applyEdits write s.regs.rdi t.mem (edits q xs) := by
  induction max generalizing t with
  | @stop k closed =>
    have old := reads.append.2.cons.1
    by_cases eq : k.order = q.top
    · obtain ⟨u,run,atU,mem⟩ := checkTop1 e h l.1 eq
      rw [←mem] at old
      obtain ⟨w,tail,ready,endMem⟩ := checkInsert e atU l old
      refine ⟨w,?_,ready,?_⟩
      · simpa only [walk,if_pos eq,List.append_nil] using run.append tail
      rw [edits,endMem,mem]
    obtain ⟨u,run,atU,mem⟩ := checkTop0 e h l.1 eq
    have miss : q.tag k.buddy ≠ freeTag k.order :=
      fun a => closed ⟨Nat.lt_of_le_of_ne l.1.2.1 eq,a⟩
    have field := reads.append.1
    rw [if_neg eq,←mem] at field
    obtain ⟨v,pr,atV,_,mv⟩ := checkProbe1 e atU (l.2.1 eq) field.cons.1 miss
    rw [←mem,←mv] at old
    obtain ⟨w,tail,ready,endMem⟩ := checkInsert e atV l old
    refine ⟨w,?_,ready,?_⟩
    · simpa only [walk,if_neg eq] using (run.append pr).append tail
    rw [edits,endMem,mv,mem]
  | @join k rest free parent ih =>
    obtain ⟨u,run,atU,mem⟩ := checkTop0 e h l.1 (Nat.ne_of_lt free.1)
    have f := reads.append.1
    rw [←mem] at f
    have hdr := HeapFree.inside l.2.1.1
    obtain ⟨v,pr,atV,buddy,mv⟩ := checkProbe0 e atU hdr f.cons.1 free.2
    rw [←mv] at f
    obtain ⟨w,det,atW,bd,mw⟩ := checkDetach e atV l.1 l.2.1 f buddy
    obtain ⟨x,up,atX,mx⟩ := checkPromote e atW l.1 hdr bd
    rw [mw,mv,mem] at mx
    have hd := afterJoin e.valid (law e.valid _) l reads
    rw [←mx] at hd
    obtain ⟨z,tail,ready,endMem⟩ := ih atX l.2.2.2 hd
    refine ⟨z,?_,ready,?_⟩
    · rw [walk]
      exact ((run.append pr).append (det.append up)).append tail
    rw [endMem,mx,edits]
    simp only [applyEdits,List.foldl_append]

theorem walkBound (b p : Val) (q : Request) (xs : Chain) :
    (walk b p q xs).length ≤ 26*xs.depth+19 := by
  induction xs with
  | stop k =>
    rw [walk]
    split <;> cases hn : q.first k.order <;> simp [top,probe,attach,hn,Chain.depth]
  | join k rest ih =>
    cases hp : q.prev k.buddy <;> cases hn : q.next k.buddy <;>
      simp [walk,top,probe,detach,hp,hn,Chain.depth] <;> omega

theorem bound (e : Boundary r b s q) : (events b s q).length ≤ 930 := by
  cases eq : q.block with
  | none => simp [events,path,eq,beginFree,leave]
  | some k =>
    have := stepsBound (maximal q k) (e.valid.layout _ eq) e.valid
    have := walkBound b s.regs.rdi q (chain q k)
    simp [events,path,eq,beginFree,prepare,leave]
    omega

end Libp2p.HeapFree.X86_64
