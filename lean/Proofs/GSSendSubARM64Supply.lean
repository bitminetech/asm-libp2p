import Proofs.GSSendSubARM64CopyRun
namespace Libp2p.GSSendSub.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 1400000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}

open SeenFind (AtByte)

open GSRpc (code emit encoding emit_append)


theorem sendRun (e : CallBoundary b s q) (z : Reserved b s q) (nz : place q ≠ 0) {p w : Word} {m : Memory}
    (h : Writing s t (b+308) p w m) (lt : Partial b s q m)
    (can : Offsets (ptr s) q p (optionBytes 4 (sends q)).length) :
    ∃ u, Segment b t (sendCheck b s ++ (if sends q then sendWrite b p else [])) u ∧
      Writing s u (b+336) (p+word (optionBytes 4 (sends q)).length) (flag (sends q))
        (GSRpc.emit Memory.write8 p m (optionBytes 4 (sends q))) := by
  obtain ⟨⟨ip,live,stk,env,regs,fp,ar,off,mem⟩,pt,d⟩ := h
  have st := lt.full e z nz
  have im := fullImage e st
  have part1 := lt.sends e z nz
  have rr := (e.request 72 (by decide) (by decide)).1
  have g0 := st.2.1 _ _ rr
  rw [sendBytes] at can ⊢
  cases hv : sends q
  · rw [hv] at part1 can
    simp only [flag,Bool.false_eq_true,↓reduceIte,List.length_cons,List.length_nil,GSRpc.emit] at can part1 ⊢
    simp [word,GSRpc.word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,topicSlot,source,origin,atPayload,GSSendSub.address] at ip live stk env fp mem ar off im pt part1 g0
    have other := env
    simp [ambient,stk,live] at other
    let path : List (Fin 91) := [77, 78]
    have all : Located b t path ∧ trace b t path = (sendCheck b s ++ []) ∧
        Writing s (roll b t path) (b+336) (p+word 0) 0 m := by
      simp [path,trace,Located,roll,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
        State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
        evalAddrMode,MemWidth.bytes,address,logic,GSAlloc.ARM64.carryFlag,
        word,GSRpc.word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,
        ip,live,stk,env,fp,mem,ar,off,im,pt,part1,g0,Kept,ambient,other,sendCheck,sendWrite,Cursor,Writing,topicSlot,source,origin,atPayload,GSSendSub.address]
      all_goals
        intro i hi h29 h30 h31
        simp [State.readReg64,RegFile.read,RegFile.write,h29,h30,h31,keepSmall hi 2#5 (by decide),keepSmall hi 4#5 (by decide),keepSmall hi 5#5 (by decide)]
        simpa [State.readReg64,RegFile.read,h31] using regs i hi h29 h30 h31
    exact ⟨_,all.2.1 ▸ all.1.run,all.2.2⟩
  · rw [hv] at part1 can
    simp only [flag,Bool.false_eq_true,↓reduceIte,List.length_cons,List.length_nil,GSRpc.emit] at can part1 ⊢
    have lt1 : Partial b s q (Memory.write8 m p 32) := byteStable lt can.head 32
    have st1 := lt1.full e z nz
    have im1 := fullImage e st1
    have lt2 : Partial b s q (Memory.write8 (Memory.write8 m p 32) (p+1) 1) := byteStable lt1 can.rest.head 1
    have im2 := fullImage e (lt2.full e z nz)
    have g1 := (st.2.2.1 _ _).trans (writable e nz can.head).2
    have g2 := (st1.2.2.1 _ _).trans (writable e nz can.rest.head).2
    simp [word,GSRpc.word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,topicSlot,source,origin,atPayload,GSSendSub.address] at ip live stk env fp mem ar off im im1 im2 g1 g2 pt part1 g0
    have other := env
    simp [ambient,stk,live] at other
    let path : List (Fin 91) := [77, 78, 79, 80, 81, 82, 83]
    have all : Located b t path ∧ trace b t path = (sendCheck b s ++ sendWrite b p) ∧
        Writing s (roll b t path) (b+336) (p+word 2) 1 (Memory.write8 (Memory.write8 m p 32) (p+1) 1) := by
      simp [path,trace,Located,roll,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
        State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
        evalAddrMode,MemWidth.bytes,address,logic,GSAlloc.ARM64.carryFlag,
        word,GSRpc.word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,
        ip,live,stk,env,fp,mem,ar,off,im,im1,im2,g1,g2,pt,part1,g0,Kept,ambient,other,sendCheck,sendWrite,Cursor,Writing,topicSlot,source,origin,atPayload,GSSendSub.address]
      all_goals
        intro i hi h29 h30 h31
        simp [State.readReg64,RegFile.read,RegFile.write,h29,h30,h31,keepSmall hi 2#5 (by decide),keepSmall hi 4#5 (by decide),keepSmall hi 5#5 (by decide)]
        simpa [State.readReg64,RegFile.read,h31] using regs i hi h29 h30 h31
    exact ⟨_,all.2.1 ▸ all.1.run,all.2.2⟩

end Libp2p.GSSendSub.ARM64
