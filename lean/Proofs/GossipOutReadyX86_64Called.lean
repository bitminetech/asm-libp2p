import Proofs.GossipOutReadyReference
import Proofs.GossipOutReadyX86_64Flags
namespace Libp2p.GossipOutReady.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}



variable {m n : Mem} {x : Entry} {xs : List Entry}

theorem called (e : Boundary r b s q) (h : AtPC s t (b+71) m)
    (st : Saved s q m) {a : Word} {x : Entry} {xs : List Entry}
    (key : t.regs.rsi = s.regs.rsi) (peer : word x.sub.push.peer = q.peer) (sub : x.sub.subscribe = true)
    (pos : t.regs.rdx = a) (cnt : t.regs.r8 = word (xs.length+1)) (nz : word (xs.length+1) ≠ 0)
    (bound : a.toNat+16 ≤ q.size)
    (gU : r.read (s.regs.rdi+a) 8) (gF : r.read (s.regs.rdi+a+8) 8)
    (used : peek m (s.regs.rdi+a) = GSSendSub.flag x.used) (flags : peek m (s.regs.rdi+a+8) = x.sub.flags) :
    ∃ u, Segment r b t (invoke b s a) u ∧ AtPC s u (if decision x = 0 then b+188 else b+174) (checked s a x xs m) := by
  obtain ⟨ip,live,regs,stk,mem⟩ := h
  have first := peek_other (i:=8) (j:=96) s m a (by decide) (by decide) (by decide)
  have state := first.trans st.state
  have d0 := st.stable
  have im0 := loaded e d0
  have d1 := packed d0 96 a (by decide)
  have im1 := loaded e d1
  have g0 := (e.stack 96 (by decide)).2
  have d2 := packed d1 24 (a+456) (by decide)
  have im2 := loaded e d2
  have g1 := (e.stack 24 (by decide)).2
  have d3 := packed d2 32 (word xs.length) (by decide)
  have im3 := loaded e d3
  have g2 := (e.stack 32 (by decide)).2
  have d4 := packed d3 88 (word x.sub.push.peer) (by decide)
  have im4 := loaded e d4
  have g3 := (e.stack 88 (by decide)).2
  have d5 := packed d4 104 1 (by decide)
  have im5 := loaded e d5
  have g4 := (e.stack 104 (by decide)).2
  have d6 := packed d5 112 (GSSendSub.flag (GSSendSub.wants x.sub)) (by decide)
  have im6 := loaded e d6
  have g5 := (e.stack 112 (by decide)).2
  have d7 := packed d6 120 (GSSendSub.flag (GSSendSub.sends x.sub)) (by decide)
  have im7 := loaded e d7
  have g6 := (e.stack 120 (by decide)).2
  have rd := (e.stack 8 (by decide)).1
  have gr := (e.requestRead 16 (by decide))
  have gu := gU
  have gf := gF
  have can := e.branch 188 (by decide)
  have v0 := (readRequest e d3 16 (by decide)).trans (e.header.2.2.1.trans peer.symm)
  have readState (z : Word) (fit : z.toNat+8 ≤ q.size) :
      peek (poke (poke (poke (poke (poke m (frame s+word 96) a) (frame s+word 24) (a+456)) (frame s+word 32) (word xs.length)) (frame s+word 88) (word x.sub.push.peer)) (frame s+word 104) 1) (s.regs.rdi+z) = peek m (s.regs.rdi+z) := by
    rw [stackOther e fit _ 104 (by decide)]
    rw [stackOther e fit _ 88 (by decide)]
    rw [stackOther e fit _ 32 (by decide)]
    rw [stackOther e fit _ 24 (by decide)]
    rw [stackOther e fit _ 96 (by decide)]
  have u0 := (readState a (by omega)).trans used
  have u1 := readState (a+8) (by have := e.valid.table.2.2.2; bv_omega)
  rw [← BitVec.add_assoc,flags] at u1
  have w : x.sub.flags >>> 2 &&& 1#64 = GSSendSub.flag (GSSendSub.wants x.sub) := by
    simp only [GSSendSub.wants,sub,Bool.true_and]
    exact bit _ 2
  have f : x.sub.flags >>> 3 &&& 1#64 = GSSendSub.flag (GSSendSub.sends x.sub) := by
    simp only [GSSendSub.sends,sub,Bool.true_and]
    exact bit _ 3
  have dec : word (xs.length+1) - 1 = word xs.length := by
    simp [word,BitVec.ofNat_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  simp [word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,read,write,arg,slot] at ip live stk mem regs can pos cnt nz dec key state im0 im1 im2 im3 im4 im5 im6 im7 g0 g1 g2 g3 g4 g5 g6 rd gr gu gf v0 u0 u1
  obtain ⟨k0,k1,k2,k3,k4,k5,k6,k7,k8,k9,k10⟩ := regs
  let path : List (Fin 53) := [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42]
  have all : Located b t path ∧ trace t path = invoke b s a ∧
      (∀ o ∈ invoke b s a, permits r o) ∧
      AtPC s (roll t path) (if decision x = 0 then b+188 else b+174) (checked s a x xs m) := by
    by_cases skip : GSSendSub.flag x.used &&& x.sub.flags = 0#64 <;>
    simp [path,trace,Located,roll,effect,regular,jump137,logicReg,plus,store,load,shiftRight,branch,cmp,zero,
      permits,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,Value.isZero,
      Cpu.undefBit,Value.writeView,ret,PeerEvict.X86_64.zeroCompare,HeapFree.X86_64.different,
      HeapFree.X86_64.zeroTest,ShellSize.X86_64.trunc_quad,word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,read,write,arg,slot,
      Kept,AtPC,Size.mask,Value.trunc,wordMask,ip,live,stk,mem,k0,k1,k2,k3,k4,k5,k6,k7,k8,k9,k10,can,pos,cnt,nz,dec,key,state,im0,im1,im2,im3,im4,im5,im6,im7,g0,g1,g2,g3,g4,g5,g6,rd,gr,gu,gf,v0,u0,u1,w,f,decision,skip,beq_eq_false_iff_ne,invoke,checked,prepare]
  obtain ⟨l,tr,ok,rest⟩ := all
  exact ⟨_,tr ▸ l.run e.code (tr.symm ▸ ok),rest⟩

end Libp2p.GossipOutReady.X86_64
