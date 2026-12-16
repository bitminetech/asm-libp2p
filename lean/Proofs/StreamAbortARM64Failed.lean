import Proofs.StreamAbortARM64Check
namespace Libp2p.StreamAbort.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 4800000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}

theorem pathFailed (e : CallBoundary b s q) (zero : q.kind = 0#64) (ours : flags q &&& 1#64 ≠ 0#64) (target : q.target = 3#64) (fit32 : ¬room q < 32#64) :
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
  obtain ⟨⟨grant0,f0⟩,⟨grant1,f1⟩,⟨grant2,f2⟩,⟨grant3,f3⟩,⟨grant4,f4⟩,⟨grant5,f5⟩,⟨grant6,f6⟩,⟨grant7,f7⟩,⟨grant8,f8⟩,⟨grant9,f9⟩⟩ := savedFields e
  obtain ⟨w1,im1,w2,im2,w3,im3,w4,im4,w5,im5,_⟩ := failedWrites e fit32
  have bound : ¬(room q).toNat < 32 := fit32
  simp [pair,frame,ptr,arg,actions,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.spAligned,Reg.x29,Reg.lr,State.readReg64,RegFile.read,word] at a d im g0 g1 grant0 f0 grant1 f1 grant2 f2 grant3 f3 grant4 f4 grant5 f5 grant6 f6 grant7 f7 grant8 f8 grant9 f9 w1 im1 w2 im2 w3 im3 w4 im4 w5 im5
  simp [Check,path,entry,event,trace,Located,roll,scalar,r64,address,accesses,instructions,
      PeerRelease.ARM64.accesses,State.setPC,State.setMem,State.writeReg64,State.readReg64,
      State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,ambient,allowed,
      ptr,arg,actions,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,evalAddrMode,MemWidth.bytes,
      e.start,e.running,e.code,OnStreamClose.ARM64.compare_z,OnStreamClose.ARM64.carry,
      bit7,bit0,State.spAligned,frame,pair,StreamReset.ARM64.Kept,
      pending,emit,record,delivery,notice,show offset q + count q = cursor q from rfl,show extent q - cursor q = room q from rfl,
      zero,ours,target,fit32,bound,a,d,im,g0,g1,grant0,f0,grant1,f1,grant2,f2,grant3,f3,grant4,f4,grant5,f5,grant6,f6,grant7,f7,grant8,f8,grant9,f9,w1,im1,w2,im2,w3,im3,w4,im4,w5,im5] <;>
    (try simp only [BitVec.sub_eq_add_neg,show -16#64 = 18446744073709551600#64 by decide,true_and]) <;> (intro i hi h29 h30 h31; simp [State.readReg64,RegFile.read,RegFile.write,h29,h30,h31,keepReg i hi 0#5 (by decide),keepReg i hi 1#5 (by decide),keepReg i hi 2#5 (by decide),keepReg i hi 3#5 (by decide),keepReg i hi 4#5 (by decide),keepReg i hi 5#5 (by decide),keepReg i hi 6#5 (by decide),keepReg i hi 7#5 (by decide),keepReg i hi 8#5 (by decide),keepReg i hi 9#5 (by decide),keepReg i hi 10#5 (by decide),keepReg i hi 11#5 (by decide),keepReg i hi 12#5 (by decide)])

end Libp2p.StreamAbort.ARM64
