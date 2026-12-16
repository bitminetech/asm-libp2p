import Proofs.GossipOutReadyReference
import Proofs.GossipOutReadyARM64Flags
namespace Libp2p.GossipOutReady.ARM64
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
theorem called (e : CallBoundary b s q) (h : AtPC s t (b+72) m)
    (st : Saved s q m) {a : Word} {x : Entry} {xs : List Entry}
    (key : t.readReg64 .x1 = input s) (peer : word x.sub.push.peer = q.peer) (sub : x.sub.subscribe = true)
    (pos : t.readReg64 .x2 = a) (cnt : t.readReg64 .x4 = word (xs.length+1)) (nz : word (xs.length+1) ≠ 0)
    (bound : a.toNat+16 ≤ q.size)
    (gU : m.canRead (ptr s+a) 8 = true) (gF : m.canRead (ptr s+a+8) 8 = true)
    (used : peek m (ptr s+a) = GSSendSub.flag x.used) (flags : peek m (ptr s+a+8) = x.sub.flags) :
    ∃ u, Segment b t (invoke b s a) u ∧ AtPC s u (if decision x = 0 then b+172 else b+160) (checked s a x xs m) := by
  obtain ⟨ip,live,stk,env,regs,fp,mem⟩ := h
  have first := peek_other (i:=16) (j:=96) s m a (by decide) (by decide) (by decide)
  have state := first.trans st.state
  have d0 := st.stable
  have im0 := loaded e d0
  have d1 := packed d0 96 a (by decide)
  have im1 := loaded e d1
  have g0 := (d0.2.2.1 _ _).trans (e.stack 96 (by decide)).2
  have d2 := packed d1 24 (a+456) (by decide)
  have im2 := loaded e d2
  have g1 := (d1.2.2.1 _ _).trans (e.stack 24 (by decide)).2
  have d3 := packed d2 32 (word xs.length) (by decide)
  have im3 := loaded e d3
  have g2 := (d2.2.2.1 _ _).trans (e.stack 32 (by decide)).2
  have d4 := packed d3 88 (word x.sub.push.peer) (by decide)
  have im4 := loaded e d4
  have g3 := (d3.2.2.1 _ _).trans (e.stack 88 (by decide)).2
  have d5 := packed d4 104 1 (by decide)
  have im5 := loaded e d5
  have g4 := (d4.2.2.1 _ _).trans (e.stack 104 (by decide)).2
  have d6 := packed d5 112 (GSSendSub.flag (GSSendSub.wants x.sub)) (by decide)
  have im6 := loaded e d6
  have g5 := (d5.2.2.1 _ _).trans (e.stack 112 (by decide)).2
  have d7 := packed d6 120 (GSSendSub.flag (GSSendSub.sends x.sub)) (by decide)
  have im7 := loaded e d7
  have g6 := (d6.2.2.1 _ _).trans (e.stack 120 (by decide)).2
  have rd := d1.2.1 _ _ (e.stack 16 (by decide)).1
  have gr := d3.2.1 _ _ (e.requestRead 16 (by decide))
  have gu : (Memory.write64 (Memory.write64 (Memory.write64 (Memory.write64 (Memory.write64 m (frame s+word 96) a) (frame s+word 24) (a+456)) (frame s+word 32) (word xs.length)) (frame s+word 88) (word x.sub.push.peer)) (frame s+word 104) 1).canRead (ptr s+a) 8 = true := by
    repeat apply PeerEvict.ARM64.writeWordReadable
    exact gU
  have gf : (Memory.write64 (Memory.write64 (Memory.write64 (Memory.write64 (Memory.write64 m (frame s+word 96) a) (frame s+word 24) (a+456)) (frame s+word 32) (word xs.length)) (frame s+word 88) (word x.sub.push.peer)) (frame s+word 104) 1).canRead (ptr s+a+8) 8 = true := by
    repeat apply PeerEvict.ARM64.writeWordReadable
    exact gF
  have v0 := (readRequest e d3 16 (by decide)).trans (e.header.2.2.1.trans peer.symm)
  have readState (z : Word) (fit : z.toNat+8 ≤ q.size) :
      peek (poke (poke (poke (poke (poke m (frame s+word 96) a) (frame s+word 24) (a+456)) (frame s+word 32) (word xs.length)) (frame s+word 88) (word x.sub.push.peer)) (frame s+word 104) 1) (ptr s+z) = peek m (ptr s+z) := by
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
  have sp := spAlignedOf ({s with sp := frame s} : State) (alignment e)
  simp [word,frame,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,input,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.xzr,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,spills] at ip live stk mem fp sp pos cnt nz dec key state im0 im1 im2 im3 im4 im5 im6 im7 g0 g1 g2 g3 g4 g5 g6 rd gr gu gf v0 u0 u1
  have context := env
  simp [ambient,stk,live,frame,BitVec.sub_eq_add_neg] at context
  let path : List (Fin 50) := [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39]
  have all : Located b t path ∧ trace b t path = invoke b s a ∧
      AtPC s (roll b t path) (if decision x = 0 then b+172 else b+160) (checked s a x xs m) := by
    by_cases skip : GSSendSub.flag x.used &&& x.sub.flags = 0#64 <;>
    simp [path,trace,Located,roll,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,
      word,frame,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,input,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,spills,ambient,Kept,AtPC,
      context,ip,live,stk,mem,fp,sp,pos,cnt,nz,dec,key,state,im0,im1,im2,im3,im4,im5,im6,im7,g0,g1,g2,g3,g4,g5,g6,rd,gr,gu,gf,v0,u0,u1,w,f,decision,skip,beq_eq_false_iff_ne,invoke,checked,prepare]
    repeat' apply And.intro
    all_goals first | exact env | skip
    all_goals
      intro i hi h29 h30 h31
      have prev := regs i hi h29 h30 h31
      simp [State.readReg64,RegFile.read,h31] at prev
      simp [State.readReg64,RegFile.read,RegFile.write,h29,h30,h31,prev,
        keepSmall hi 0#5 (by decide), keepSmall hi 1#5 (by decide), keepSmall hi 2#5 (by decide), keepSmall hi 3#5 (by decide), keepSmall hi 4#5 (by decide), keepSmall hi 5#5 (by decide),keepSmall hi 6#5 (by decide),keepSmall hi 7#5 (by decide)]
  exact ⟨_,all.2.1 ▸ all.1.run,all.2.2⟩

end Libp2p.GossipOutReady.ARM64
