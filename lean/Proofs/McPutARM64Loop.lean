import Proofs.CopyARM64Entry
import Proofs.McPutARM64Record
namespace Libp2p.McPut.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 5200000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}

open StreamReset.ARM64 (widen thenWrite Kept)

private theorem compareEq (x y : Word) : (VarintLength.ARM64.compareFlags x y).z = (x == y) :=
  Copy.ARM64.compare_zero x y

theorem clearedPlan (e : CallBoundary b s q) {n : Nat} (hn : n ≤ q.tx) : Plan b s q (cleared b s q n) := by
  induction n with
  | zero => exact filledPlan e
  | succ n ih =>
    rw [show cleared b s q (n+1) = Memory.write64 (cleared b s q n) (row (ptr s) q + word (80+8*n)) 0 from rfl]
    exact (ih (by omega)).record e (80+8*n) (by unfold stride; omega) 0

theorem one (e : CallBoundary b s q) (n : Nat) (hn : n < q.tx) (d : Live s t (b+176)) (mem : t.mem = cleared b s q n) (st : ptr t = ptr s) (head : t.readReg64 .x3 = word q.head) (cur : t.readReg64 .x4 = cursor (ptr s) q n) (lim : t.readReg64 .x5 = row (ptr s) q + word (stride q)) :
    ∃ u, Segment b t (loopTrace b s q n) u ∧ Live s u (if n+1 < q.tx then b+176 else b+192) ∧ u.mem = cleared b s q (n+1) ∧ ptr u = ptr s ∧ u.readReg64 .x3 = word q.head ∧ u.readReg64 .x4 = cursor (ptr s) q (n+1) ∧ u.readReg64 .x5 = row (ptr s) q + word (stride q) := by
  have stack := d.sp
  have fp := d.fp
  have a := spAlignedOf t (by rw [d.sp]; have := e.stackAlignment; unfold frame; bv_omega)
  have keepReg (i : BitVec 5) (hi : 16 ≤ i.toNat) (j : BitVec 5) (hj : j.toNat < 16) :
      i ≠ j := by intro eq; subst i; omega
  have ch := allChanges ((clearedPlan e (Nat.le_of_lt hn)).rest e)
  have im := loaded e ch
  have im' := loaded e (allChanges ((clearedPlan e hn).rest e))
  have wr := (ch.2.2.1 _ _).trans (rowWrite e (80+8*n) (by unfold stride;omega))
  change (cleared b s q n).canWrite (cursor (ptr s) q n) 8 = true at wr
  have branch : cursor (ptr s) q (n+1) = row (ptr s) q + word (stride q) ↔ ¬ n+1 < q.tx := by
    simpa [ne_eq] using not_congr (e.valid.cursorNe (ptr s) hn)
  have inc := advanceCursor (ptr s) q n
  have nextMem : cleared b s q (n+1) = Memory.write64 (cleared b s q n) (cursor (ptr s) q n) 0 := rfl
  rw [nextMem] at im'

  simp [State.spAligned,stack,word,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
    State.readReg64,RegFile.read,Reg.x29,Reg.lr] at fp a im im' wr st head cur lim inc branch nextMem
  let path := loopPath
  have loc : Located b t path ∧ trace b t path = loopTrace b s q n ∧
      (roll b t path).pc = (if n+1 < q.tx then b+176 else b+192) ∧ (roll b t path).status = .Running ∧
      (roll b t path).sp = frame s ∧ (roll b t path).readReg64 .x29 = frame s ∧
      (roll b t path).mem = cleared b s q (n+1) ∧ ptr (roll b t path) = ptr s ∧ (roll b t path).readReg64 .x3 = word q.head ∧ (roll b t path).readReg64 .x4 = cursor (ptr s) q (n+1) ∧ (roll b t path).readReg64 .x5 = row (ptr s) q + word (stride q) := by
    by_cases lt : n+1 < q.tx <;> simp [path,loopPath,Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,logic,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,

      a,im,im',wr,st,head,cur,lim,inc,branch,nextMem,lt,loopTrace,compareEq]
  obtain ⟨run,tr,pc,live,sp,fp',args⟩ := loc
  refine ⟨_,?_,⟨pc,live,sp,fp',?_,?_⟩,args⟩
  · rw [← show trace b t (loopPath) = _ from tr]
    exact run.run
  · refine Eq.trans ?_ d.env
    by_cases lt : n+1 < q.tx <;> simp [ambient,path,loopPath,Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,logic,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,

      a,im,im',wr,st,head,cur,lim,inc,branch,nextMem,lt,loopTrace,compareEq]
  · intro i hi ha hb hc
    refine Eq.trans ?_ (d.regs i hi ha hb hc)
    by_cases lt : n+1 < q.tx <;> simp [ha,hb,hc,keepReg i hi 0#5 (by decide),keepReg i hi 1#5 (by decide),keepReg i hi 2#5 (by decide),keepReg i hi 3#5 (by decide),keepReg i hi 4#5 (by decide),keepReg i hi 5#5 (by decide),keepReg i hi 6#5 (by decide),keepReg i hi 7#5 (by decide),keepReg i hi 8#5 (by decide),keepReg i hi 9#5 (by decide),keepReg i hi 10#5 (by decide),keepReg i hi 11#5 (by decide),keepReg i hi 12#5 (by decide),keepReg i hi 13#5 (by decide),keepReg i hi 14#5 (by decide),keepReg i hi 15#5 (by decide),
      path,loopPath,Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,logic,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,

      a,im,im',wr,st,head,cur,lim,inc,branch,nextMem,lt,loopTrace,compareEq]

theorem reset (e : CallBoundary b s q) (d : Live s t (b+176)) (mem : t.mem = filled b s q)
    (st : ptr t = ptr s) (head : t.readReg64 .x3 = word q.head) (cur : t.readReg64 .x4 = cursor (ptr s) q 0) (lim : t.readReg64 .x5 = row (ptr s) q + word (stride q)) :
    ∃ u, Segment b t (clearedTrace b s q q.tx) u ∧ Live s u (b+192) ∧
      u.mem = cleared b s q q.tx ∧ ptr u = ptr s ∧ u.readReg64 .x3 = word q.head := by
  have iter (n : Nat) (hn : n ≤ q.tx) :
      ∃ u, Segment b t (clearedTrace b s q n) u ∧
        Live s u (if n < q.tx then b+176 else b+192) ∧
        u.mem = cleared b s q n ∧ ptr u = ptr s ∧ u.readReg64 .x3 = word q.head ∧ u.readReg64 .x4 = cursor (ptr s) q n ∧ u.readReg64 .x5 = row (ptr s) q + word (stride q) := by
    induction n with
    | zero =>
      rw [if_pos (show 0 < q.tx from e.valid.words.1)]
      exact ⟨t,.stop _,d,mem,st,head,cur,lim⟩
    | succ n ih =>
      obtain ⟨v,pre,l,m,p,h,c,w⟩ := ih (by omega)
      rw [if_pos (show n < q.tx from hn)] at l
      obtain ⟨u,seg,rest⟩ := one e n hn l m p h c w
      refine ⟨u,?_,rest⟩
      simpa only [clearedTrace,List.range_succ,List.flatMap_append,List.flatMap_singleton] using pre.append seg
  obtain ⟨u,trace,live,m,p,h,_⟩ := iter q.tx (Nat.le_refl _)
  rw [if_neg (Nat.lt_irrefl _)] at live
  exact ⟨u,trace,live,m,p,h⟩

end Libp2p.McPut.ARM64
