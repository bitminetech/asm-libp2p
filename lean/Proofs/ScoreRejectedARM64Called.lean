import Proofs.ScoreRejectedARM64Read
namespace Libp2p.ScoreRejected.ARM64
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
variable {r : Delivery} {rs : List Delivery}


theorem called (e : CallBoundary b s q) (h : AtPC s t (b+36) m)
    (st : Saved s q m) {a : Word}
    (pos : t.readReg64 .x2 = a) (cnt : t.readReg64 .x4 = word (rs.length+1))
    (nz : word (rs.length+1) ≠ 0)
    (val : (m.read16 a).zeroExtend 64 = word r.peer) (rd : m.canRead a 2 = true) :
    ∃ u, Segment b t (invoke b s a) u ∧
      AtPC s u (b+2784) (prepare Memory.write64 (arg s) a r rs m) ∧
      ptr u = ptr s ∧ input u = arg s ∧ u.readReg64 .lr = b+76 ∧ u.fpsr = t.fpsr := by
  obtain ⟨ip,live,stk,env,regs,fp,mem,vec⟩ := h
  have d1 := packed st 0 (a+2) (by decide)
  have d2 := packed d1 8 (word rs.length) (by decide)
  have d3 := adjusted st a r rs
  have g1 := (full st).2.2.1 _ _ |>.trans (e.stack 24 (by decide)).2
  have g2 := (full d1).2.2.1 _ _ |>.trans (e.stack 32 (by decide)).2
  have g3 := (full d2).2.2.1 _ _ |>.trans (e.stack 40 (by decide)).2
  have g4 := (full d3).2.1 _ _ (e.stack 16 (by decide)).1
  have im := loaded e (full st)
  have im1 := loaded e (full d1)
  have im2 := loaded e (full d2)
  have im3 := loaded e (full d3)
  have state := pop16 e d3
  have dec : word (rs.length+1) - 1 = word rs.length := by simp [word,BitVec.ofNat_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  have sp := spAlignedOf ({s with sp := frame s} : State) (alignment e).1
  simp [prepare,word,frame,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,input,ScoreInvalid.ARM64.ptr,ScoreInvalid.ARM64.arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5] at ip live stk fp mem sp pos cnt nz val rd dec im im1 im2 im3 g1 g2 g3 g4 state
  have context := env
  simp [contextState,ambient,stk,live,frame,BitVec.sub_eq_add_neg] at context
  let path : List (Fin 25) := [9, 10, 11, 12, 13, 14, 15, 16, 17, 18]
  have all : Located b t path ∧ trace b t path = invoke b s a ∧
      AtPC s (roll b t path) (b+2784) (prepare Memory.write64 (arg s) a r rs m) ∧ ptr (roll b t path) = ptr s ∧ input (roll b t path) = arg s ∧ (roll b t path).readReg64 .lr = b+76 ∧ (roll b t path).fpsr = t.fpsr := by
    simp [path,trace,Located,roll,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,
      word,frame,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,input,ScoreInvalid.ARM64.ptr,ScoreInvalid.ARM64.arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,
      ip,live,stk,fp,mem,sp,Kept,AtPC,contextState,ambient,context,pos,cnt,nz,val,rd,dec,im,im1,im2,im3,g1,g2,g3,g4,state,invoke,prepare,BitVec.add_assoc,beq_eq_false_iff_ne]
    repeat' apply And.intro
    all_goals first | exact vec | exact env | skip
    all_goals
      intro i hi h29 h30 h31
      have prev := regs i hi h29 h30 h31
      simp [State.readReg64,RegFile.read,h31] at prev
      simp [State.readReg64,RegFile.read,RegFile.write,h29,h30,h31,prev,
        keepSmall hi 0#5 (by decide), keepSmall hi 1#5 (by decide), keepSmall hi 2#5 (by decide), keepSmall hi 3#5 (by decide), keepSmall hi 4#5 (by decide), keepSmall hi 5#5 (by decide)]
  exact ⟨_,all.2.1 ▸ all.1.run,all.2.2⟩

end Libp2p.ScoreRejected.ARM64
