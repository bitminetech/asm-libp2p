import Proofs.AddFromListARM64Memory
namespace Libp2p.AddFromList.ARM64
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
theorem called (e : CallBoundary b s q) (h : AtPC s t (b+20) m)
    (st : Saved s q m) {a : Word}
    (key : input t = input s) (topic : r.topic = q.topic) (now : r.now = q.now)
    (pos : t.readReg64 .x2 = a) (cnt : t.readReg64 .x4 = word (rs.length+1))
    (nz : word (rs.length+1) ≠ 0)
    (val : (m.read32 a).zeroExtend 64 = word r.peer) (rd : m.canRead a 4 = true) :
    ∃ u, Segment b t (invoke b s a) u ∧
      AtPC s u (b-28128) (prepare Memory.write64 (frame s) a r rs m) ∧
      ptr u = ptr s ∧ input u = arg s ∧ u.readReg64 .lr = b+76 := by
  obtain ⟨ip,live,stk,env,regs,fp,mem⟩ := h
  have d0 := st.stable
  have d1 := packed d0 24 (a+4) (by decide)
  have d2 := packed d1 32 (word rs.length) (by decide)
  have d3 := packed d2 48 (word r.peer) (by decide)
  have d4 := packed d3 56 (word r.topic) (by decide)
  have d5 := (savedPrepare st a r rs).1
  have g1 := (d0.2.2.1 _ _).trans (e.stack 24 (by decide)).2
  have g2 := (d1.2.2.1 _ _).trans (e.stack 32 (by decide)).2
  have g3 := (d2.2.2.1 _ _).trans (e.stack 48 (by decide)).2
  have g4 := (d3.2.2.1 _ _).trans (e.stack 56 (by decide)).2
  have g5 := (d4.2.2.1 _ _).trans (e.stack 64 (by decide)).2
  have g6 := d5.stable.2.1 _ _ (e.stack 16 (by decide)).1
  have g7 := d3.2.1 _ _ (e.requestRead 0 (by decide))
  have g8 := d4.2.1 _ _ (e.requestRead 16 (by decide))
  have first := readRequest e d3 0 (by decide)
  simp [word,peek] at first
  have v0 := first.trans (e.header.1.trans (congrArg word topic.symm))
  have v1 := (readRequest e d4 16 (by decide)).trans (e.header.2.2.trans now.symm)
  have im := loaded e d0
  have im1 := loaded e d1
  have im2 := loaded e d2
  have im3 := loaded e d3
  have im4 := loaded e d4
  have im5 := loaded e d5.stable
  have state := d5.state
  have dec : word (rs.length+1) - 1 = word rs.length := by simp [word,BitVec.ofNat_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  have sp := spAlignedOf ({s with sp := frame s} : State) (alignment e)
  simp [prepared,prepare,word,frame,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,input,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5] at ip live stk fp mem sp pos cnt nz val rd dec im im1 im2 im3 g1 g2 g3 g4 state g5 g6 g7 g8 v0 v1 im4 im5 key
  have context := env
  simp [ambient,stk,live,frame,BitVec.sub_eq_add_neg] at context
  let path : List (Fin 26) := [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18]
  have all : Located b t path ∧ trace b t path = invoke b s a ∧
      AtPC s (roll b t path) (b-28128) (prepare Memory.write64 (frame s) a r rs m) ∧ ptr (roll b t path) = ptr s ∧ input (roll b t path) = arg s ∧ (roll b t path).readReg64 .lr = b+76 := by
    simp [path,trace,Located,roll,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,
      word,frame,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,input,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,
      ip,live,stk,fp,mem,sp,Kept,AtPC,ambient,context,pos,cnt,nz,val,rd,dec,im,im1,im2,im3,g1,g2,g3,g4,g5,g6,g7,g8,v0,v1,im4,im5,key,state,invoke,prepare,BitVec.add_assoc,beq_eq_false_iff_ne]
    repeat' apply And.intro
    all_goals first | exact env | skip
    all_goals
      intro i hi h29 h30 h31
      have prev := regs i hi h29 h30 h31
      simp [State.readReg64,RegFile.read,h31] at prev
      simp [State.readReg64,RegFile.read,RegFile.write,h29,h30,h31,prev,
        keepSmall hi 0#5 (by decide), keepSmall hi 1#5 (by decide), keepSmall hi 2#5 (by decide), keepSmall hi 3#5 (by decide), keepSmall hi 4#5 (by decide), keepSmall hi 5#5 (by decide)]
  exact ⟨_,all.2.1 ▸ all.1.run,all.2.2⟩


end Libp2p.AddFromList.ARM64
