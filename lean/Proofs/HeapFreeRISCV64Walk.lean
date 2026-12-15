import Proofs.HeapFreeRISCV64Detach00
import Proofs.HeapFreeRISCV64Detach01
import Proofs.HeapFreeRISCV64Detach10
import Proofs.HeapFreeRISCV64Detach11
import Proofs.HeapFreeRISCV64Choose0
import Proofs.HeapFreeRISCV64Choose1
import Proofs.HeapFreeRISCV64Promote
import Proofs.HeapFreeRISCV64Top0
import Proofs.HeapFreeRISCV64Top1
import Proofs.HeapFreeRISCV64Probe0
import Proofs.HeapFreeRISCV64Probe1
import Proofs.HeapFreeRISCV64Insert0
import Proofs.HeapFreeRISCV64Insert1
noncomputable section
namespace Libp2p.HeapFree.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 reg29 reg30 put28 put29 put30)
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}



variable {k : Block} {r : Chain}

theorem checkInsert (e : Boundary c p s) (l43 : Live c p s t 43)
    (h : Loop c k t) (l : Layout c.q (.stop k))
    (old : loadWord p t (c.state+word (head k.order)) = link (c.q.first k.order))
    (tag : t.regs.get? .x29 = some (freeTag k.order)) :
    ∃ u, Segment c.base c.caller t (attach c k) u ∧ Live c p s u 52 ∧
      u.mem = (applyEdits (storeWord p) c.state t (insert c.q k)).mem := by
  cases hn : c.q.first k.order
  · exact checkInsert0 e l43 h l old tag hn
  exact checkInsert1 e l43 h l old tag hn

theorem checkDetach (e : Boundary c p s) (l26 : Live c p s t 26)
    (h : Loop c k t) (fit : k.InHeap c.q)
    (l : Linked c.q k.order k.buddy) (hd : Holds (loadWord p t) c.state (joinFields c.q k))
    (bd : t.regs.get? .x5 = some (word k.buddy))
    (ba : t.regs.get? .x6 = some (c.state+word (c.q.start+k.buddy))) :
    ∃ u, Segment c.base c.caller t (detach c k) u ∧ Live c p s u 37 ∧
      Loop c k u ∧ u.regs.get? .x5 = some (word k.buddy) ∧
      u.mem = (applyEdits (storeWord p) c.state t (unlink c.q k)).mem := by
  cases hp : c.q.prev k.buddy <;> cases hn : c.q.next k.buddy
  · exact checkDetach00 e l26 h fit l hd bd ba hp hn
  · exact checkDetach01 e l26 h fit l hd bd ba hp hn
  · exact checkDetach10 e l26 h fit l hd bd ba hp hn
  exact checkDetach11 e l26 h fit l hd bd ba hp hn

theorem checkChoose (e : Boundary c p s) (l37 : Live c p s t 37)
    (h : Loop c k t) (fit : k.InHeap c.q) (hdr : Header c.q k.buddy)
    (bd : t.regs.get? .x5 = some (word k.buddy)) :
    ∃ u, Segment c.base c.caller t (choose c k) u ∧ Live c p s u 39 ∧
      Fixed c k u ∧ u.regs.get? .x13 = some (word k.parent.pos) ∧ u.mem = t.mem := by
  by_cases cond : k.pos ≤ k.buddy
  · exact checkChoose1 e l37 h fit hdr bd cond
  exact checkChoose0 e l37 h fit hdr bd cond

theorem checkWalk (e : Boundary c p s) (l20 : Live c p s t 20)
    (h : Loop c k t) (max : Maximal c.q k r) (l : Layout c.q r)
    (reads : Holds (loadWord p t) c.state (fields c.q r)) :
    ∃ u, Segment c.base c.caller t (walk c r) u ∧ Live c p s u 52 ∧
      u.mem = (applyEdits (storeWord p) c.state t (edits c.q r)).mem := by
  induction max generalizing t with
  | @stop k closed =>
    have old := reads.append.2.cons.1
    by_cases eq : k.order = c.q.top
    · obtain ⟨u,run,lu,atU,tag,mem⟩ := checkTop1 e l20 h l.1 eq
      rw [←sameRead p mem] at old
      obtain ⟨w,tail,ready,endMem⟩ := checkInsert e lu atU l old tag
      refine ⟨w,?_,ready,?_⟩
      · simpa only [walk,if_pos eq,List.append_nil] using run.append tail
      rw [edits,endMem,sameWrites p c.state mem]
    obtain ⟨u,run,lu,atU,tag,mem⟩ := checkTop0 e l20 h l.1 eq
    have miss : c.q.tag k.buddy ≠ freeTag k.order :=
      fun a => closed ⟨Nat.lt_of_le_of_ne l.1.2.1 eq,a⟩
    have field := reads.append.1
    rw [if_neg eq,←sameRead p mem] at field
    obtain ⟨v,pr,lv,atV,tag',_,_,mv⟩ := checkProbe1 e lu atU tag (l.2.1 eq) field.cons.1 miss
    rw [←sameRead p (mv.trans mem)] at old
    obtain ⟨w,tail,ready,endMem⟩ := checkInsert e lv atV l old tag'
    refine ⟨w,?_,ready,?_⟩
    · simpa only [walk,if_neg eq] using (run.append pr).append tail
    rw [edits,endMem,sameWrites p c.state (mv.trans mem)]
  | @join k rest free parent ih =>
    obtain ⟨u,run,lu,atU,tag,mem⟩ := checkTop0 e l20 h l.1 (Nat.ne_of_lt free.1)
    have f := reads.append.1
    rw [←sameRead p mem] at f
    have hdr := inside l.2.1.1
    obtain ⟨v,pr,lv,atV,_,buddy,addr,mv⟩ := checkProbe0 e lu atU tag hdr f.cons.1 free.2
    rw [←sameRead p mv] at f
    obtain ⟨w,det,lw,atW,bd,mw⟩ := checkDetach e lv atV l.1 l.2.1 f buddy addr
    obtain ⟨x,sel,lx,atX,pos,mx⟩ := checkChoose e lw atW l.1 hdr bd
    obtain ⟨y,up,ly,atY,my⟩ := checkPromote e lx atX pos
    have memory := (my.trans mx).trans (mw.trans (sameWrites p c.state (mv.trans mem) _))
    have hd := afterJoin e.valid (law e) l reads
    rw [←sameRead p memory] at hd
    obtain ⟨z,tail,ready,endMem⟩ := ih ly atY l.2.2.2 hd
    refine ⟨z,?_,ready,?_⟩
    · rw [walk]
      exact ((((run.append pr).append det).append sel).append up).append tail
    rw [endMem,sameWrites p c.state memory,edits]
    simp only [applyEdits,List.foldl_append]

end Libp2p.HeapFree.RISCV64
