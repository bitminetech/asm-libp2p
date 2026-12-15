import Proofs.IdxDelX86_64Choose
namespace Libp2p.IdxDel.X86_64
open X86 hiding Region
open TopicGet.Scan.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 50000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false

variable {m n : Mem} {r : Rights} {b : Val} {s t u : Cpu} {q : Request}



theorem repairLoop (e : Boundary r b s q) {i k : Nat} {xs : List Entry}
    (inv : Frame (b+112) s q (word (pos q k)) (word (pos q i)) t)
    (safe : Intact s q i t.mem) (earlier : k < i) (size : i + xs.length = q.entries.length)
    (sub : ∀ x ∈ xs, x ∈ q.target :: q.entries)
    (data : TableAt (s.mem.readSize .q) (read32 s.mem) s.mem.read s.regs.rdi s.regs.rdx q i xs) :
    ∃ u h j, Segment r b t (repairTrace b s.regs.rdi s.regs.rsi s.regs.rdx q i (pos q k) xs) u ∧
      Frame (b+202) s q h j u ∧ Stable (owned s q) s.mem u.mem ∧
      u.mem = repair q write s.regs.rdi i (pos q k) t.mem xs := by
  induction xs generalizing i k t with
  | nil =>
    rw [TableAt] at data
    have rd := (safe.unread i (by omega) (by simp at size; omega)).trans data
    obtain ⟨v,path,iv,mv⟩ := empty e (pos_lt e.valid i) rd inv safe.stable
    have hk := pos_lt e.valid k
    have limit := e.valid.upper
    have ne : word (pos q k) ≠ word q.slots :=
      fun eq => Nat.ne_of_lt hk ((word_eq (by omega) limit).mp eq)
    obtain ⟨w,last,iw,mw⟩ := atHole e ne iv (by rw [mv]; exact safe.stable)
    obtain ⟨u,clearRun,iu,mu⟩ := clear e hk iw (by rw [mw,mv]; exact safe.stable)
    rw [mw,mv] at mu
    exact ⟨u,_,_,(path.append last).append clearRun,iu,
      by rw [mu]; exact storeStable safe.stable hk _,mu⟩
  | cons x xs ih =>
    rw [TableAt] at data
    simp only [List.length_cons] at size
    have hx := sub x (by simp)
    have tail : ∀ a ∈ xs, a ∈ q.target :: q.entries :=
      fun a ha => sub a (List.mem_cons_of_mem _ ha)
    have rd := (safe.unread i (by omega) (by omega)).trans data.1
    have hi := pos_lt e.valid i
    obtain ⟨v,probe,iv,num,mv⟩ := occupied e hi hx rd inv safe.stable
    have hk := pos_lt e.valid k
    have limit := e.valid.upper
    have ne : word (pos q k) ≠ word q.slots :=
      fun eq => Nat.ne_of_lt hk ((word_eq (by omega) limit).mp eq)
    obtain ⟨w,branch,iw,mw⟩ := rehash e (x:=x) ne ⟨iv,num⟩ (by rw [mv]; exact safe.stable)
    obtain ⟨y,acc,hashed,iy,my⟩ := hashEntry e hx iw (by rw [mw,mv]; exact safe.stable) data.2.1
    obtain ⟨z,test,iz,origin,mz⟩ := checkHole e ne iy (by rw [my,mw,mv]; exact safe.stable)
    have inside : i < q.slots := by have := e.valid.vacancy; omega
    obtain ⟨a,choice,ma,act⟩ := choosePath e (x:=x) earlier inside ⟨iz,origin⟩
      (by rw [mz,my,mw,mv]; exact safe.stable)
    rw [mz,my,mw,mv] at ma
    have path := (((probe.append branch).append hashed).append test).append choice
    rw [repairTrace,repair]
    by_cases gap : crosses q.slots (pos q k) (pos q i) (home q x) = true
    · rw [if_pos gap] at act
      rw [if_pos gap,if_pos gap]
      obtain ⟨d,shift,id',md⟩ := move e (x:=x) hk hi (by rw [ma]; exact rd) act (by rw [ma]; exact safe.stable)
      rw [ma] at md
      have nextSafe := (safe.store e earlier (value x)).skip
      obtain ⟨f,more,if',mf⟩ := advance e (i:=i) id' (by rw [md]; exact nextSafe.stable)
      rw [md] at mf
      obtain ⟨u,h,j,rest,last,stable,mem⟩ := ih if' (by rw [mf]; exact nextSafe)
        (by omega) (by omega) tail data.2.2
      rw [mf] at mem
      exact ⟨u,h,j,path.append ((shift.append more).append rest),last,stable,mem⟩
    · rw [if_neg gap] at act
      rw [if_neg gap,if_neg gap]
      obtain ⟨f,more,if',mf⟩ := advance e (i:=i) act (by rw [ma]; exact safe.stable)
      rw [ma] at mf
      obtain ⟨u,h,j,rest,last,stable,mem⟩ := ih if' (by rw [mf]; exact safe.skip)
        (by omega) (by omega) tail data.2.2
      rw [mf] at mem
      exact ⟨u,h,j,path.append (more.append rest),last,stable,mem⟩

theorem eraseLoop (e : Boundary r b s q) {i : Nat} {xs : List Entry}
    (inv : Frame (b+112) s q (word q.slots) (word (pos q i)) t)
    (safe : Intact s q i t.mem) (size : i + xs.length = q.entries.length)
    (sub : ∀ x ∈ xs, x ∈ q.target :: q.entries)
    (data : TableAt (s.mem.readSize .q) (read32 s.mem) s.mem.read s.regs.rdi s.regs.rdx q i xs) :
    ∃ u h j, Segment r b t (eraseTrace b s.regs.rdi s.regs.rsi s.regs.rdx q i xs) u ∧
      Frame (b+202) s q h j u ∧ Stable (owned s q) s.mem u.mem ∧
      u.mem = erase q write s.regs.rdi i t.mem xs := by
  induction xs generalizing i t with
  | nil =>
    rw [TableAt] at data
    have rd := (safe.unread i (by omega) (by simp at size; omega)).trans data
    obtain ⟨v,path,iv,mv⟩ := empty e (pos_lt e.valid i) rd inv safe.stable
    obtain ⟨u,last,iu,mu⟩ := absent e rfl iv (by rw [mv]; exact safe.stable)
    exact ⟨u,_,_,path.append last,iu,by rw [mu,mv]; exact safe.stable,mu.trans mv⟩
  | cons x xs ih =>
    rw [TableAt] at data
    simp only [List.length_cons] at size
    have hx := sub x (by simp)
    have tail : ∀ a ∈ xs, a ∈ q.target :: q.entries :=
      fun a ha => sub a (List.mem_cons_of_mem _ ha)
    have rd := (safe.unread i (by omega) (by omega)).trans data.1
    have hi := pos_lt e.valid i
    obtain ⟨v,probe,iv,num,mv⟩ := occupied e hi hx rd inv safe.stable
    obtain ⟨w,branch,iw,numW,mw⟩ := search e (x:=x) rfl ⟨iv,num⟩ (by rw [mv]; exact safe.stable)
    rw [mv] at mw
    rw [eraseTrace,erase]
    by_cases found : x.index = q.target.index
    · rw [if_pos found,if_pos found]
      obtain ⟨y,test,iy,my⟩ := hit e hx found ⟨iw,numW⟩ (by rw [mw]; exact safe.stable)
      obtain ⟨z,begin,iz,mz⟩ := beginRepair e iy (by rw [my,mw]; exact safe.stable)
      obtain ⟨f,more,if',mf⟩ := advance e (i:=i) iz (by rw [mz,my,mw]; exact safe.stable)
      rw [mz,my,mw] at mf
      obtain ⟨u,h,j,rest,last,stable,mem⟩ := repairLoop e (k:=i) if' (by rw [mf]; exact safe.skip)
        (by omega) (by omega) tail data.2.2
      rw [mf] at mem
      exact ⟨u,h,j,((probe.append branch).append test).append ((begin.append more).append rest),
        last,stable,mem⟩
    · rw [if_neg found,if_neg found]
      obtain ⟨y,test,iy,my⟩ := miss e hx found ⟨iw,numW⟩ (by rw [mw]; exact safe.stable)
      obtain ⟨f,more,if',mf⟩ := advance e (i:=i) iy (by rw [my,mw]; exact safe.stable)
      rw [my,mw] at mf
      obtain ⟨u,h,j,rest,last,stable,mem⟩ := ih if' (by rw [mf]; exact safe.skip)
        (by omega) tail data.2.2
      rw [mf] at mem
      exact ⟨u,h,j,((probe.append branch).append test).append (more.append rest),last,stable,mem⟩

end Libp2p.IdxDel.X86_64
