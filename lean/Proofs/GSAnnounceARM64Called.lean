import Proofs.GSAnnounceARM64Memory
namespace Libp2p.GSAnnounce.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}

open SeenFind (AtByte)
variable {r : Entry} {rs : List Entry}
theorem called (e : CallBoundary b s q) (h : AtPC s t (b+24) m)
    (st : Saved s q m) {a : Word}
    (key : input t = input s) (topic : r.topic = q.topic) (sub : r.subscribe = q.subscribe)
    (flags : r.flags = q.flags)
    (pos : t.readReg64 .x2 = a) (cnt : t.readReg64 .x4 = word (rs.length+1))
    (nz : word (rs.length+1) ≠ 0) :
    ∃ u, Segment b t (invoke b s) u ∧
      AtPC s u (b-8848) (prepare Memory.write64 (frame s) a r rs m) ∧
      ptr u = ptr s+a ∧ input u = arg s ∧ u.readReg64 .lr = b+96 := by
  obtain ⟨ip,live,stk,env,regs,fp,mem⟩ := h
  have first := peek_other (i:=16) (j:=88) s m a (by decide) (by decide) (by decide)
  have state := first.trans st.state
  have d0 := st.stable
  have im0 := loaded e d0
  have d1 := packed d0 88 a (by decide)
  have g0 := (d0.2.2.1 _ _).trans (e.stack 88 (by decide)).2
  have im1 := loaded e d1
  have d2 := packed d1 24 (a+184) (by decide)
  have g1 := (d1.2.2.1 _ _).trans (e.stack 24 (by decide)).2
  have im2 := loaded e d2
  have d3 := packed d2 32 (word rs.length) (by decide)
  have g2 := (d2.2.2.1 _ _).trans (e.stack 32 (by decide)).2
  have im3 := loaded e d3
  have d4 := packed d3 96 r.topic (by decide)
  have g3 := (d3.2.2.1 _ _).trans (e.stack 96 (by decide)).2
  have im4 := loaded e d4
  have d5 := packed d4 104 (GSSendSub.inner r) (by decide)
  have g4 := (d4.2.2.1 _ _).trans (e.stack 104 (by decide)).2
  have im5 := loaded e d5
  have d6 := packed d5 112 (GSSendSub.flag (GSSendSub.wants r)) (by decide)
  have g5 := (d5.2.2.1 _ _).trans (e.stack 112 (by decide)).2
  have im6 := loaded e d6
  have d7 := packed d6 120 (GSSendSub.flag (GSSendSub.sends r)) (by decide)
  have g6 := (d6.2.2.1 _ _).trans (e.stack 120 (by decide)).2
  have im7 := loaded e d7
  have rd := d1.2.1 _ _ (e.stack 16 (by decide)).1
  have gr0 := d3.2.1 _ _ (e.requestRead 16 (by decide))
  have v0 : peek (poke (poke (poke m (frame s+word 88) a) (frame s+word 24) (a+184)) (frame s+word 32) (word rs.length)) (input s+word 16) = r.topic := by
    rw [readRequest e d3 16 (by decide)]
    simpa only [topic,sub,flags,GSSendSub.inner,GSSendSub.wants,GSSendSub.sends] using e.header.2.2.1
  have gr1 := d4.2.1 _ _ (e.requestRead 24 (by decide))
  have v1 : peek (poke (poke (poke (poke m (frame s+word 88) a) (frame s+word 24) (a+184)) (frame s+word 32) (word rs.length)) (frame s+word 96) r.topic) (input s+word 24) = (GSSendSub.inner r) := by
    rw [readRequest e d4 24 (by decide)]
    simpa only [topic,sub,flags,GSSendSub.inner,GSSendSub.wants,GSSendSub.sends] using e.header.2.2.2.1
  have gr2 := d5.2.1 _ _ (e.requestRead 32 (by decide))
  have v2 : peek (poke (poke (poke (poke (poke m (frame s+word 88) a) (frame s+word 24) (a+184)) (frame s+word 32) (word rs.length)) (frame s+word 96) r.topic) (frame s+word 104) (GSSendSub.inner r)) (input s+word 32) = (GSSendSub.flag (GSSendSub.wants r)) := by
    rw [readRequest e d5 32 (by decide)]
    simpa only [topic,sub,flags,GSSendSub.inner,GSSendSub.wants,GSSendSub.sends] using e.header.2.2.2.2.1
  have gr3 := d6.2.1 _ _ (e.requestRead 40 (by decide))
  have v3 : peek (poke (poke (poke (poke (poke (poke m (frame s+word 88) a) (frame s+word 24) (a+184)) (frame s+word 32) (word rs.length)) (frame s+word 96) r.topic) (frame s+word 104) (GSSendSub.inner r)) (frame s+word 112) (GSSendSub.flag (GSSendSub.wants r))) (input s+word 40) = (GSSendSub.flag (GSSendSub.sends r)) := by
    rw [readRequest e d6 40 (by decide)]
    simpa only [topic,sub,flags,GSSendSub.inner,GSSendSub.wants,GSSendSub.sends] using e.header.2.2.2.2.2
  have dec : word (rs.length+1) - 1 = word rs.length := by simp [word,BitVec.ofNat_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  have sp := spAlignedOf ({s with sp := frame s} : State) (alignment e)
  simp [prepared,prepare,word,frame,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,input,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5] at ip live stk fp mem sp pos cnt nz dec key state im0 g0 im1 g1 im2 g2 im3 g3 im4 g4 im5 g5 im6 g6 im7 rd gr0 v0 gr1 v1 gr2 v2 gr3 v3
  have context := env
  simp [ambient,stk,live,frame,BitVec.sub_eq_add_neg] at context
  let path : List (Fin 36) := [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23]
  have all : Located b t path ∧ trace b t path = invoke b s ∧
      AtPC s (roll b t path) (b-8848) (prepare Memory.write64 (frame s) a r rs m) ∧ ptr (roll b t path) = ptr s+a ∧ input (roll b t path) = arg s ∧ (roll b t path).readReg64 .lr = b+96 := by
    simp [path,trace,Located,roll,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,
      word,frame,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,input,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,
      ip,live,stk,fp,mem,sp,Kept,AtPC,ambient,context,pos,cnt,nz,dec,key,state,im0,g0,im1,g1,im2,g2,im3,g3,im4,g4,im5,g5,im6,g6,im7,rd,gr0,v0,gr1,v1,gr2,v2,gr3,v3,invoke,prepare,BitVec.add_assoc,beq_eq_false_iff_ne]
    repeat' apply And.intro
    all_goals first | exact env | skip
    all_goals
      intro i hi h29 h30 h31
      have prev := regs i hi h29 h30 h31
      simp [State.readReg64,RegFile.read,h31] at prev
      simp [State.readReg64,RegFile.read,RegFile.write,h29,h30,h31,prev,
        keepSmall hi 0#5 (by decide), keepSmall hi 1#5 (by decide), keepSmall hi 2#5 (by decide), keepSmall hi 3#5 (by decide), keepSmall hi 4#5 (by decide), keepSmall hi 5#5 (by decide)]
  exact ⟨_,all.2.1 ▸ all.1.run,all.2.2⟩


end Libp2p.GSAnnounce.ARM64
