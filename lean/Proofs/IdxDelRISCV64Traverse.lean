import Proofs.IdxDelRISCV64Choose
import Proofs.IdxDelRISCV64Occupied
import Proofs.IdxDelRISCV64Advance
noncomputable section
namespace Libp2p.IdxDel.RISCV64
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




theorem storeEq {m : Machine} (h : t.mem = m.mem) (a : Word) (v : Cell) (p : Mapping) :
    (storeCell p t a v).mem = (storeCell p m a v).mem :=
  MuxRst.RISCV64.patchU32_mem_congr _ _ _ _ h

theorem repairLoop (e : Boundary c p s) {i k : Nat} {xs : List Entry}
    (inv : Frame c p s t 41 (word (pos c.q k)) (some (word (pos c.q i))))
    (safe : Intact c p s i t) {m : Machine} (same : t.mem = m.mem) (earlier : k < i) (size : i + xs.length = c.q.entries.length)
    (sub : ∀ x ∈ xs, x ∈ c.q.target :: c.q.entries)
    (data : TableAt (loadWord p s) (loadCell p s) (p.view s).byteAt c.state c.table c.q i xs) :
    ∃ u h j, Segment c.base c.caller t (repairTrace c.base c.state c.key c.table c.q i (pos c.q k) xs) u ∧
      Frame c p s u 69 h (some j) ∧
      u.mem = (repair c.q (storeCell p) c.state i (pos c.q k) m xs).mem := by
  induction xs generalizing i k t m with
  | nil =>
    rw [TableAt] at data
    have rd := (safe.unread i (by omega) (by simp at size; omega)).trans data
    obtain ⟨v,path,iv,mv⟩ := empty e (pos_lt e.valid i) rd inv
    have hk := pos_lt e.valid k
    have limit := e.valid.upper
    have ne : word (pos c.q k) ≠ word c.q.slots :=
      fun eq => Nat.ne_of_lt hk ((word_eq (by omega) limit).mp eq)
    obtain ⟨w,last,iw,mw⟩ := atHole e ne iv
    obtain ⟨u,clearRun,iu,mu⟩ := clear e hk iw
    have final := storeEq (mw.trans (mv.trans same)) (cell c.state (pos c.q k)) 0 p
    exact ⟨u,_,_,(path.append last).append clearRun,iu,mu.trans final⟩
  | cons x xs ih =>
    rw [TableAt] at data
    simp only [List.length_cons] at size
    have hx := sub x (by simp)
    have tail : ∀ a ∈ xs, a ∈ c.q.target :: c.q.entries :=
      fun a ha => sub a (List.mem_cons_of_mem _ ha)
    have rd := (safe.unread i (by omega) (by omega)).trans data.1
    have hi := pos_lt e.valid i
    obtain ⟨v,probe,iv,num,mv⟩ := occupied e hi hx rd inv
    have hk := pos_lt e.valid k
    have limit := e.valid.upper
    have ne : word (pos c.q k) ≠ word c.q.slots :=
      fun eq => Nat.ne_of_lt hk ((word_eq (by omega) limit).mp eq)
    obtain ⟨w,branch,iw,mw⟩ := rehash e (x:=x) ne ⟨iv,num⟩
    obtain ⟨y,acc,hashed,iy,my⟩ := hashEntry e hx iw (safe.transport (mw.trans mv)) data.2.1
    obtain ⟨z,test,iz,origin,numZ,mz⟩ := checkHole e ne iy
    have inside : i < c.q.slots := by have := e.valid.vacancy; omega
    obtain ⟨a,choice,ma,act⟩ := choosePath e (x:=x) earlier inside ⟨iz,origin,numZ⟩
    rw [mz,my,mw,mv] at ma
    have path := (((probe.append branch).append hashed).append test).append choice
    rw [repairTrace,repair]
    by_cases gap : crosses c.q.slots (pos c.q k) (pos c.q i) (home c.q x) = true
    · rw [if_pos gap] at act
      rw [if_pos gap,if_pos gap]
      obtain ⟨d,shift,id',md⟩ := move e (x:=x) hk act
      have memD := md.trans (storeEq (ma.trans same) (cell c.state (pos c.q k)) (value x) p)
      have curD := md.trans (storeEq ma (cell c.state (pos c.q k)) (value x) p)
      have nextSafe := (safe.store e earlier (value x)).skip
      obtain ⟨f,more,if',mf⟩ := advance e (i:=i) id'

      obtain ⟨u,h,j,rest,last,mem⟩ := ih if' (nextSafe.transport (mf.trans curD)) (mf.trans memD)
        (by omega) (by omega) tail data.2.2
      exact ⟨u,h,j,path.append ((shift.append more).append rest),last,mem⟩
    · rw [if_neg gap] at act
      rw [if_neg gap,if_neg gap]
      obtain ⟨f,more,if',mf⟩ := advance e (i:=i) act
      rw [ma] at mf
      obtain ⟨u,h,j,rest,last,mem⟩ := ih if' (safe.skip.transport mf) (mf.trans same)
        (by omega) (by omega) tail data.2.2
      exact ⟨u,h,j,path.append (more.append rest),last,mem⟩

theorem eraseLoop (e : Boundary c p s) {i : Nat} {xs : List Entry}
    (inv : Frame c p s t 41 (word c.q.slots) (some (word (pos c.q i))))
    (safe : Intact c p s i t) {m : Machine} (same : t.mem = m.mem) (size : i + xs.length = c.q.entries.length)
    (sub : ∀ x ∈ xs, x ∈ c.q.target :: c.q.entries)
    (data : TableAt (loadWord p s) (loadCell p s) (p.view s).byteAt c.state c.table c.q i xs) :
    ∃ u h j, Segment c.base c.caller t (eraseTrace c.base c.state c.key c.table c.q i xs) u ∧
      Frame c p s u 69 h (some j) ∧
      u.mem = (erase c.q (storeCell p) c.state i m xs).mem := by
  induction xs generalizing i t m with
  | nil =>
    rw [TableAt] at data
    have rd := (safe.unread i (by omega) (by simp at size; omega)).trans data
    obtain ⟨v,path,iv,mv⟩ := empty e (pos_lt e.valid i) rd inv
    obtain ⟨u,last,iu,mu⟩ := absent e rfl iv
    exact ⟨u,_,_,path.append last,iu,mu.trans (mv.trans same)⟩
  | cons x xs ih =>
    rw [TableAt] at data
    simp only [List.length_cons] at size
    have hx := sub x (by simp)
    have tail : ∀ a ∈ xs, a ∈ c.q.target :: c.q.entries :=
      fun a ha => sub a (List.mem_cons_of_mem _ ha)
    have rd := (safe.unread i (by omega) (by omega)).trans data.1
    have hi := pos_lt e.valid i
    obtain ⟨v,probe,iv,num,mv⟩ := occupied e hi hx rd inv
    obtain ⟨w,branch,iw,numW,mw⟩ := search e (x:=x) rfl ⟨iv,num⟩
    rw [mv] at mw
    rw [eraseTrace,erase]
    by_cases found : x.index = c.q.target.index
    · rw [if_pos found,if_pos found]
      obtain ⟨y,test,iy,my⟩ := hit e hx found ⟨iw,numW⟩
      obtain ⟨z,begin,iz,mz⟩ := beginRepair e iy
      obtain ⟨f,more,if',mf⟩ := advance e (i:=i) iz
      rw [mz,my,mw] at mf
      obtain ⟨u,h,j,rest,last,mem⟩ := repairLoop e (k:=i) if' (safe.skip.transport mf) (mf.trans same)
        (by omega) (by omega) tail data.2.2
      exact ⟨u,h,j,((probe.append branch).append test).append ((begin.append more).append rest),
        last,mem⟩
    · rw [if_neg found,if_neg found]
      obtain ⟨y,test,iy,my⟩ := miss e hx found ⟨iw,numW⟩
      obtain ⟨f,more,if',mf⟩ := advance e (i:=i) iy
      rw [my,mw] at mf
      obtain ⟨u,h,j,rest,last,mem⟩ := ih if' (safe.skip.transport mf) (mf.trans same)
        (by omega) tail data.2.2
      exact ⟨u,h,j,((probe.append branch).append test).append (more.append rest),last,mem⟩

end Libp2p.IdxDel.RISCV64
