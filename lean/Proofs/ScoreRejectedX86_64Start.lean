import Proofs.ScoreRejectedX86_64Read
namespace Libp2p.ScoreRejected.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}



variable {m n : Mem} {x : Delivery} {xs : List Delivery}


theorem start (e : Boundary r b s q) (h : AtPC s t (b+8) (spills s))
    (key : t.regs.rsi = s.regs.rsi) :
    ∃ u, Segment r b t (initTrace b s) u ∧
      AtPC s u (b+33) (started s q.cfg) ∧ u.regs.rsi = first s.regs.rsi ∧
      u.regs.rdx = word q.rows.length ∧ u.mxcsr = t.mxcsr := by
  obtain ⟨ip,live,regs,stk,mem⟩ := h
  have st : Saved s q (spills s) := unchanged _ _
  have d1 := packed st 24 (word q.cfg.topic) (by decide)
  have g1 := (e.stack 40 (by decide)).2
  have g2 := (e.stack 48 (by decide)).2
  have im := loaded e (full st)
  have im1 := loaded e (full d1)
  have rd := e.requestRead.2
  have topic : read (spills s) s.regs.rsi = word q.cfg.topic := by
    refine (kept (full st) ?_).trans e.header.1
    intro x z hx
    apply (e.separate x hx).2.2.2.2
    apply asRegion.mp
    apply subrange 0 (show 0+8 ≤ 48 by decide)
    simpa [word] using z
  have num : read (spills s) (s.regs.rsi+8) = word q.rows.length := by
    refine (kept (full st) ?_).trans e.header.2
    intro x z hx
    exact (e.separate x hx).2.2.2.2 (asRegion.mp (subrange 8 (by decide) z))
  simp [word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,read,write,arg,slot,Kept,prepare,save] at ip live stk mem regs key g1 g2 im im1 topic num rd
  obtain ⟨k0,k1,k2,k3,k4,k5,k6,k7,k8⟩ := regs
  let path : List (Fin 24) := [2, 3, 4, 5, 6]
  have all : Located b t path ∧ trace t path = initTrace b s ∧
      (∀ o ∈ initTrace b s, permits r o) ∧
      AtPC s (roll t path) (b+33) (started s q.cfg) ∧ (roll t path).regs.rsi = first s.regs.rsi ∧ (roll t path).regs.rdx = word q.rows.length ∧ (roll t path).mxcsr = t.mxcsr := by
    simp [path,trace,Located,roll,effect,regular,jump57,plus,store,load,shiftRight,branch,cmp,zero,
      permits,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,Value.isZero,
      Cpu.undefBit,Value.writeView,ret,PeerEvict.X86_64.zeroCompare,HeapFree.X86_64.different,
      HeapFree.X86_64.zeroTest,ShellSize.X86_64.trunc_quad,word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,read,write,arg,slot,
      ip,live,stk,mem,Kept,k0,k1,k2,k3,k4,k5,k6,k7,k8,AtPC,key,g1,g2,im,im1,topic,num,rd,initTrace,first,started,initRequest,e.requestRead.1,e.requestRead.2]
  obtain ⟨l,tr,ok,rest⟩ := all
  exact ⟨_,tr ▸ l.run e.code (tr.symm ▸ ok),rest⟩

end Libp2p.ScoreRejected.X86_64
