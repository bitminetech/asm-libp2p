import Proofs.GSAnnounceX86_64Memory
namespace Libp2p.GSAnnounce.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 4800000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}



variable {m n : Mem} {x : Entry} {xs : List Entry}


theorem called (e : Boundary r b s q) (h : AtPC s t (b+20) m)
    (st : Saved s q m) {a : Word}
    (key : t.regs.rsi = s.regs.rsi) (topic : x.topic = q.topic) (sub : x.subscribe = q.subscribe)
    (flags : x.flags = q.flags)
    (pos : t.regs.rdx = a) (cnt : t.regs.r8 = word (xs.length+1))
    (nz : word (xs.length+1) ≠ 0) :
    ∃ u, Segment r b t (invoke b s) u ∧
      u.rip = b-8800 ∧ u.ms = none ∧ Kept s u ∧ u.regs.rsp = frame s ∧
      u.mem = saveProbe b s (prepare write (frame s) a x xs m) ∧
      u.regs.rdi = s.regs.rdi+a ∧ u.regs.rsi = arg s := by
  obtain ⟨ip,live,regs,stk,mem⟩ := h

  have first := peek_other (i:=8) (j:=88) s m a (by decide) (by decide) (by decide)
  have state := first.trans st.state
  have d0 := st.stable
  have im0 := loaded e d0
  have can := e.canonicalProbe
  have g0 := (e.stack 0 (by decide)).2
  have rd := (e.stack 8 (by decide)).1
  have d1 := packed d0 88 a (by decide)
  have g1 := (e.stack 88 (by decide)).2
  have im1 := loaded e d1
  have d2 := packed d1 24 (a+184) (by decide)
  have g2 := (e.stack 24 (by decide)).2
  have im2 := loaded e d2
  have d3 := packed d2 32 (word xs.length) (by decide)
  have g3 := (e.stack 32 (by decide)).2
  have im3 := loaded e d3
  have d4 := packed d3 96 x.topic (by decide)
  have g4 := (e.stack 96 (by decide)).2
  have im4 := loaded e d4
  have d5 := packed d4 104 (GSSendSub.inner x) (by decide)
  have g5 := (e.stack 104 (by decide)).2
  have im5 := loaded e d5
  have d6 := packed d5 112 (GSSendSub.flag (GSSendSub.wants x)) (by decide)
  have g6 := (e.stack 112 (by decide)).2
  have im6 := loaded e d6
  have d7 := packed d6 120 (GSSendSub.flag (GSSendSub.sends x)) (by decide)
  have g7 := (e.stack 120 (by decide)).2
  have im7 := loaded e d7
  have gr0 := e.requestRead 16 (by decide)
  have v0 : peek (poke (poke (poke m (frame s+word 88) a) (frame s+word 24) (a+184)) (frame s+word 32) (word xs.length)) (s.regs.rsi+word 16) = x.topic := by
    rw [readRequest e d3 16 (by decide)]
    simpa only [topic,sub,flags,GSSendSub.inner,GSSendSub.wants,GSSendSub.sends] using e.header.2.2.1
  have gr1 := e.requestRead 24 (by decide)
  have v1 : peek (poke (poke (poke (poke m (frame s+word 88) a) (frame s+word 24) (a+184)) (frame s+word 32) (word xs.length)) (frame s+word 96) x.topic) (s.regs.rsi+word 24) = (GSSendSub.inner x) := by
    rw [readRequest e d4 24 (by decide)]
    simpa only [topic,sub,flags,GSSendSub.inner,GSSendSub.wants,GSSendSub.sends] using e.header.2.2.2.1
  have gr2 := e.requestRead 32 (by decide)
  have v2 : peek (poke (poke (poke (poke (poke m (frame s+word 88) a) (frame s+word 24) (a+184)) (frame s+word 32) (word xs.length)) (frame s+word 96) x.topic) (frame s+word 104) (GSSendSub.inner x)) (s.regs.rsi+word 32) = (GSSendSub.flag (GSSendSub.wants x)) := by
    rw [readRequest e d5 32 (by decide)]
    simpa only [topic,sub,flags,GSSendSub.inner,GSSendSub.wants,GSSendSub.sends] using e.header.2.2.2.2.1
  have gr3 := e.requestRead 40 (by decide)
  have v3 : peek (poke (poke (poke (poke (poke (poke m (frame s+word 88) a) (frame s+word 24) (a+184)) (frame s+word 32) (word xs.length)) (frame s+word 96) x.topic) (frame s+word 104) (GSSendSub.inner x)) (frame s+word 112) (GSSendSub.flag (GSSendSub.wants x))) (s.regs.rsi+word 40) = (GSSendSub.flag (GSSendSub.sends x)) := by
    rw [readRequest e d6 40 (by decide)]
    simpa only [topic,sub,flags,GSSendSub.inner,GSSendSub.wants,GSSendSub.sends] using e.header.2.2.2.2.2
  have dec : word (xs.length+1) - 1 = word xs.length := by
    simp [word,BitVec.ofNat_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  simp [word,frame,prepared,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,read,write,arg,slot,Kept,prepare,save] at ip live stk mem regs pos cnt nz dec key state im0 can g0 rd g1 im1 g2 im2 g3 im3 g4 im4 g5 im5 g6 im6 g7 im7 gr0 v0 gr1 v1 gr2 v2 gr3 v3
  obtain ⟨k0,k1,k2,k3,k4,k5,k6,k7,k8,k9,k10⟩ := regs
  let path : List (Fin 37) := [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23]
  have all : Located b t path ∧ trace t path = invoke b s ∧
      (∀ o ∈ invoke b s, permits r o) ∧
      (roll t path).rip = b-8800 ∧ (roll t path).ms = none ∧ Kept s (roll t path) ∧ (roll t path).regs.rsp = frame s ∧ (roll t path).mem = saveProbe b s (prepare write (frame s) a x xs m) ∧ (roll t path).regs.rdi = s.regs.rdi+a ∧ (roll t path).regs.rsi = arg s := by
    simp [path,trace,Located,roll,effect,regular,jump125,plus,store,load,shiftRight,branch,cmp,zero,
      permits,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,Value.isZero,
      Cpu.undefBit,Value.writeView,ret,PeerEvict.X86_64.zeroCompare,HeapFree.X86_64.different,
      HeapFree.X86_64.zeroTest,ShellSize.X86_64.trunc_quad,word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,read,write,arg,slot,
      ip,live,stk,mem,Kept,k0,k1,k2,k3,k4,k5,k6,k7,k8,k9,k10,AtPC,pos,cnt,nz,dec,key,state,im0,can,g0,rd,g1,im1,g2,im2,g3,im3,g4,im4,g5,im5,g6,im6,g7,im7,gr0,v0,gr1,v1,gr2,v2,gr3,v3,invoke,saveProbe,prepare,save,callEffect,Value.trunc,Size.mask,wordMask]
  obtain ⟨l,tr,ok,rest⟩ := all
  exact ⟨_,tr ▸ l.run e.code (tr.symm ▸ ok),rest⟩

end Libp2p.GSAnnounce.X86_64
