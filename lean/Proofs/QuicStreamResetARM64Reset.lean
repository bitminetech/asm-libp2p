import Proofs.QuicStreamResetARM64Check
namespace Libp2p.QuicStreamReset.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 4800000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}

theorem pathReset (e : CallBoundary b s q) (key : q.key < q.count) (index : q.index < q.count) (live : ¬q.live = 0#64) (id : q.id = q.event.stream) (spaceBound : ¬space q < 56#64) :
    Check b s q := by
  have a := spAlignedOf s e.stackAlignment
  have d := spAlignedOf {s with sp := frame s} (by
    change (frame s).toNat % 16 = 0
    have := e.stackAlignment
    unfold frame; bv_omega)
  have im := loaded e (stored s q)
  have g0 := (e.stack 0 (by decide)).2
  have g1 := (e.stack 8 (by decide)).2
  have keepReg (i : BitVec 5) (hi : 16 ≤ i.toNat) (j : BitVec 5) (hj : j.toNat < 16) :
      i ≠ j := by intro eq; subst i; omega
  obtain ⟨a0,a1,a2,a3,a45,a678⟩ := e.fields
  obtain ⟨a4,a5⟩ := a45 key index live
  have hit : matched q := ⟨key,index,live,id⟩
  obtain ⟨a6,a7,a8⟩ := a678 hit
  have roomEq : q.event.header.size - used q = space q := rfl
  obtain ⟨g2,f0⟩ := saved e (ptr s+1320) (.inl rfl) (e.r0) (a0)
  obtain ⟨g3,f1⟩ := saved e (arg s+184) (.inr (.inl rfl)) (e.r1) (a1)
  obtain ⟨g4,f2⟩ := saved e (arg s+192) (.inr (.inr (.inl rfl))) (e.r2 key) (a2 key)
  obtain ⟨g5,f3⟩ := saved e (arg s+200) (.inr (.inr (.inr (.inl rfl)))) (e.r3 key index) (a3 key index)
  obtain ⟨g6,f4⟩ := saved e (arg s+208) (.inr (.inr (.inr (.inr (.inl rfl))))) (e.r4 key index live) (a4)
  obtain ⟨g7,f5⟩ := saved e (arg s+176) (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))) (e.r5 key index live) (a5)
  obtain ⟨g8,f6⟩ := saved e (ptr s+1504) (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))) (e.r6 hit) (a6)
  obtain ⟨g9,f7⟩ := saved e (atList (ptr s) q) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))) (e.r7 hit) (a7)
  obtain ⟨g10,f8⟩ := saved e (atList (ptr s) q+16) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr rfl)))))))) (e.r8 hit) (a8)
  obtain ⟨w0,im1,w1,im2,w2,im3,w3,im4,w4,im5,_⟩ := eventWrites e hit spaceBound
  simp [pair,frame,ptr,arg,actions,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.spAligned,Reg.x29,Reg.lr,State.readReg64,RegFile.read,word,atList,dest] at a d im g0 g1 g2 f0 g3 f1 g4 f2 g5 f3 g6 f4 g7 f5 g8 f6 g9 f7 g10 f8 w0 im1 w1 im2 w2 im3 w3 im4 w4 im5
  simp [Check,path,entry,event,trace,Located,roll,scalar,r64,address,accesses,instructions,
      PeerRelease.ARM64.accesses,State.setPC,State.setMem,State.writeReg64,State.readReg64,
      State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,ambient,allowed,
      ptr,arg,actions,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,evalAddrMode,MemWidth.bytes,
      e.start,e.running,e.code,OnStreamClose.ARM64.compare_z,OnStreamClose.ARM64.carry,
      State.spAligned,frame,pair,StreamReset.ARM64.Kept,
pending,notify,enqueue,atList,dest,
      key,index,live,id,spaceBound,hit,roomEq,a,d,im,g0,g1,g2,f0,g3,f1,g4,f2,g5,f3,g6,f4,g7,f5,g8,f6,g9,f7,g10,f8,w0,im1,w1,im2,w2,im3,w3,im4,w4,im5] <;>
    (try simp only [BitVec.sub_eq_add_neg,show -16#64 = 18446744073709551600#64 by decide,true_and]) <;> (intro i hi h29 h30 h31; simp [State.readReg64,RegFile.read,RegFile.write,h29,h30,h31,keepReg i hi 0#5 (by decide),keepReg i hi 1#5 (by decide),keepReg i hi 2#5 (by decide),keepReg i hi 3#5 (by decide),keepReg i hi 4#5 (by decide),keepReg i hi 5#5 (by decide),keepReg i hi 6#5 (by decide),keepReg i hi 7#5 (by decide),keepReg i hi 8#5 (by decide),keepReg i hi 9#5 (by decide),keepReg i hi 10#5 (by decide),keepReg i hi 11#5 (by decide),keepReg i hi 12#5 (by decide)])

end Libp2p.QuicStreamReset.ARM64
