import Proofs.McPutX86_64Record
namespace Libp2p.McPut.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 5200000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}


variable {m n : Mem}
open StreamQueue.X86_64 (weaken self)

theorem clearedPlan (e : Boundary r b s q) {n : Nat} (hn : n ≤ q.tx) : Plan b s q (cleared b s q n) := by
  induction n with
  | zero => exact filledPlan e
  | succ n ih =>
    rw [show cleared b s q (n+1) = write (cleared b s q n) (row (ptr s) q + word (80+8*n)) 0 from rfl]
    exact (ih (by omega)).record e (80+8*n) (by unfold stride; omega) 0

theorem one (e : Boundary r b s q) (n : Nat) (hn : n < q.tx) (d : Live s t (b+178)) (mem : t.mem = cleared b s q n) (st : ptr t = ptr s) (head : t.regs.rcx = word q.head) (cur : t.regs.r8 = cursor (ptr s) q n) (lim : t.regs.r9 = row (ptr s) q + word (stride q)) (zero : t.regs.rax = 0) :
    ∃ u, Segment r b t (loopTrace b s q n) u ∧ Live s u (if n+1 < q.tx then b+178 else b+190) ∧ u.mem = cleared b s q (n+1) ∧ ptr u = ptr s ∧ u.regs.rcx = word q.head ∧ u.regs.r8 = cursor (ptr s) q (n+1) ∧ u.regs.r9 = row (ptr s) q + word (stride q) ∧ u.regs.rax = 0 := by
  have regs := d.regs
  unfold Kept at regs
  have ch := allChanges ((clearedPlan e (Nat.le_of_lt hn)).rest e)
  have im := loaded e ch
  have im' := loaded e (allChanges ((clearedPlan e hn).rest e))
  have wr := (rowWrite e (80+8*n) (by unfold stride;omega))
  change r.write (cursor (ptr s) q n) 8 at wr
  have branch : cursor (ptr s) q (n+1) = row (ptr s) q + word (stride q) ↔ ¬ n+1 < q.tx := by
    simpa [ne_eq] using not_congr (e.valid.cursorNe (ptr s) hn)
  have inc := advanceCursor (ptr s) q n
  have nextMem : cleared b s q (n+1) = write (cleared b s q n) (cursor (ptr s) q n) 0 := rfl
  rw [nextMem] at im'

  simp [word,read,write,ptr,arg,link,BitVec.add_assoc] at im im' wr st head cur lim inc branch nextMem zero
  let path := loopPath
  have test : Located b t path ∧
      trace t path = loopTrace b s q n ∧
      (∀ o ∈ loopTrace b s q n, permits r o) ∧
      Live s (roll t path) (if n+1 < q.tx then b+178 else b+190) ∧ (roll t path).mem = cleared b s q (n+1) ∧ ptr (roll t path) = ptr s ∧ (roll t path).regs.rcx = word q.head ∧ (roll t path).regs.r8 = cursor (ptr s) q (n+1) ∧ (roll t path).regs.r9 = row (ptr s) q + word (stride q) ∧ (roll t path).regs.rax = 0 := by
    by_cases lt : n+1 < q.tx <;> simp [path,loopPath,live_iff,d.pc,d.running,d.sp,mem,ptr,arg,link,word,regs,
      im,im',wr,st,head,cur,lim,inc,branch,nextMem,zero,lt,loopTrace,OnStreamClose.X86_64.neFlag,show canonical (b+178#64) = true from e.cLoop,
      event,trace,Located,roll,effect,Kept,load,store,callEffect,permits,
      observationAt,instructions,sites,offsets,OnStreamClose.X86_64.branch,OnStreamClose.X86_64.cmp,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
      Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,ret,read,write,BitVec.add_assoc,e.codeImage,e.entry,e.live,
      show Value.trunc .d 0#64 = 0#64 by decide,OnStreamClose.X86_64.logic_ne,OnStreamClose.X86_64.logic_e,ShellSize.X86_64.trunc_quad,
      Handle.X86_64.shift,Slot.X86_64.advanced,ShellSize.X86_64.multiplied,ptr,arg,link,word]
  obtain ⟨loc,tr,ok,rest⟩ := test
  refine ⟨roll t path,?_,rest⟩
  rw [← show trace t (loopPath) = _ from tr]
  exact loc.run e.code (tr.symm ▸ ok)

theorem reset (e : Boundary r b s q) (d : Live s t (b+178)) (mem : t.mem = filled b s q)
    (st : ptr t = ptr s) (head : t.regs.rcx = word q.head) (cur : t.regs.r8 = cursor (ptr s) q 0) (lim : t.regs.r9 = row (ptr s) q + word (stride q)) (zero : t.regs.rax = 0) :
    ∃ u, Segment r b t (clearedTrace b s q q.tx) u ∧ Live s u (b+190) ∧
      u.mem = cleared b s q q.tx ∧ ptr u = ptr s ∧ u.regs.rcx = word q.head := by
  have iter (n : Nat) (hn : n ≤ q.tx) :
      ∃ u, Segment r b t (clearedTrace b s q n) u ∧
        Live s u (if n < q.tx then b+178 else b+190) ∧
        u.mem = cleared b s q n ∧ ptr u = ptr s ∧ u.regs.rcx = word q.head ∧ u.regs.r8 = cursor (ptr s) q n ∧ u.regs.r9 = row (ptr s) q + word (stride q) ∧ u.regs.rax = 0 := by
    induction n with
    | zero =>
      rw [if_pos (show 0 < q.tx from e.valid.words.1)]
      exact ⟨t,.stop _,d,mem,st,head,cur,lim,zero⟩
    | succ n ih =>
      obtain ⟨v,pre,l,m,p,h,c,w,z⟩ := ih (by omega)
      rw [if_pos (show n < q.tx from hn)] at l
      obtain ⟨u,seg,rest⟩ := one e n hn l m p h c w z
      refine ⟨u,?_,rest⟩
      simpa only [clearedTrace,List.range_succ,List.flatMap_append,List.flatMap_singleton] using pre.append seg
  obtain ⟨u,trace,live,m,p,h,_⟩ := iter q.tx (Nat.le_refl _)
  rw [if_neg (Nat.lt_irrefl _)] at live
  exact ⟨u,trace,live,m,p,h⟩

end Libp2p.McPut.X86_64
