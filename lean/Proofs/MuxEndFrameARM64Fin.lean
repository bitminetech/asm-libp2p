import Proofs.MuxEndFrameARM64Check
namespace Libp2p.MuxEndFrame.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 4800000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}

theorem pathFin (e : CallBoundary b s q)
    (live : q.live ≠ 0#64) (rst : q.flags &&& 8#64 = 0#64) (fin : q.flags &&& 4#64 ≠ 0#64) :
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
  have hit : ¬matched q := by simp [matched,live,rst,fin]
  have endFin : finish q := by simp [finish,live,rst,fin]
  have bit3 : q.flags[3] = false := Bool.eq_false_iff.mpr (fun v => (flag3 _).mpr v rst)
  have bit2 : q.flags[2] = true := (flag2 _).mp fin
  have w := ((paired s).2.2.1 _ _).trans e.w0
  have f0 := snapshot e
  have g2 := (paired s).2.1 _ _ e.r0
  obtain ⟨g3,f1⟩ := saved e (arg s+184) (.inl rfl) e.r1 e.fields.used
  have nextIm := loaded e (changes e)
  obtain ⟨g4,f2⟩ := saved e (conn (ptr s) q+1480) (.inr (.inl rfl)) (e.r2 live) (e.fields.flags live)
  obtain ⟨g5,f3⟩ := saved e (arg s) (.inr (.inr rfl)) (e.r3 endFin) (e.fields.selected endFin)
  simp [pair,frame,ptr,arg,actions,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.spAligned,Reg.x29,Reg.lr,State.readReg64,RegFile.read,word,conn,slot,pending,detach] at a d im g0 g1 w f0 g2 g3 f1 nextIm g4 f2 g5 f3
  simp [Check,path,entry,event,trace,Located,roll,scalar,r64,address,accesses,instructions,
      PeerRelease.ARM64.accesses,State.setPC,State.setMem,State.writeReg64,State.readReg64,
      State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,ambient,allowed,
      ptr,arg,actions,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,evalAddrMode,MemWidth.bytes,
      e.start,e.running,e.code,OnStreamClose.ARM64.compare_z,OnStreamClose.ARM64.carry,
      State.spAligned,frame,pair,StreamReset.ARM64.Kept,
      conn,slot,pending,detach,word,
      live,rst,fin,hit,endFin,bit3,bit2,a,d,im,g0,g1,w,f0,g2,g3,f1,nextIm,g4,f2,g5,f3] <;>
    (try simp only [BitVec.sub_eq_add_neg,show -16#64 = 18446744073709551600#64 by decide,true_and]) <;> (try intro i hi h29 h30 h31; simp [State.readReg64,RegFile.read,RegFile.write,h29,h30,h31,keepReg i hi 0#5 (by decide),keepReg i hi 1#5 (by decide),keepReg i hi 2#5 (by decide),keepReg i hi 3#5 (by decide),keepReg i hi 4#5 (by decide),keepReg i hi 5#5 (by decide),keepReg i hi 6#5 (by decide),keepReg i hi 7#5 (by decide),keepReg i hi 8#5 (by decide),keepReg i hi 9#5 (by decide),keepReg i hi 10#5 (by decide),keepReg i hi 11#5 (by decide),keepReg i hi 12#5 (by decide)])

end Libp2p.MuxEndFrame.ARM64
