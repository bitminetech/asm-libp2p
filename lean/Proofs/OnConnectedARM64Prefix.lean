import Proofs.OnConnectedARM64Memory
import Proofs.ConnSendCloseReference
namespace Libp2p.OnConnected.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 5200000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}

theorem reserve (e : CallBoundary b s q) (hi : inTable q) (hd : dialing q) (ht : tcp q) (hf : fits q) :
    ∃ u, Segment b s (start b s q) u ∧ Cursor b s u q 0 ∧ u.mem = booked s q := by
  let path : List (Fin 40) := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]
  obtain ⟨ha,coff,soff,fields,_⟩ := e.fields
  have gh := e.handle
  have gc := e.count
  have testI : (Slot.low32 q.handle < word q.geom.count) ↔ True := by
    simpa only [iff_true,iff_false] using hi
  have carry (x y : Word) : (AddWithCarry64 x (~~~y) true).2.c = !decide (x < y) :=
    OnStreamClose.ARM64.carry x y
  obtain ⟨he,fl,us⟩ := fields hi
  have gs := e.startField
  have gr := e.header hi
  have testD : (q.header = Slot.high32 q.handle ||| 4294967296) ↔ True := by
    simpa only [iff_true,iff_false] using hd
  have gf := e.flags hi
  have testT : (q.flags &&& 1024#64 = 0#64) ↔ True := by
    simpa only [iff_true,iff_false] using ht
  have flagBit : q.flags.getLsbD 10 = false := by
    apply Bool.eq_iff_iff.mpr
    rw [← ConnSendClose.flag10]
    simp [testT]
  have gu := e.used hi
  have cap := capacity e.valid
  have f : commit q := ⟨⟨hi,hd,ht⟩,hf⟩
  have st0 := (initial s q).word (p:=(record (ptr s) q)) (v:=security q) (fun _ x => ⟨f,.inl x⟩)
  have st1 := (st0).word (p:=(record (ptr s) q)+8) (v:=updated q) (fun _ x => ⟨f,.inr (.inl x)⟩)
  have st2 := (st1).word (p:=(record (ptr s) q)+152) (v:=word (q.used+28)) (fun _ x => ⟨f,.inr (.inr (.inl x))⟩)
  have st3 := (st2).word (p:=(record (ptr s) q)+1624) (v:=word (q.used+28)) (fun _ x => ⟨f,.inr (.inr (.inr (.inl x)))⟩)

  have im0 := loaded e st0
  have gw0 := e.headerW f
  have im1 := loaded e st1
  have gw1 := (st0.2.2.1 _ _).trans (e.flagsW f)
  have im2 := loaded e st2
  have gw2 := (st1.2.2.1 _ _).trans (e.usedW f)
  have im3 := loaded e st3
  have gw3 := (st2.2.2.1 _ _).trans (e.rawW f)
  simp [ptr,arg,input,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,word,BitVec.ofNat_add,dest,record,offset,index,updated,security,booked,book] at ha coff soff gh gc testI he fl us gs gr testD gf testT flagBit gu cap im0 gw0 im1 gw1 im2 gw2 im3 gw3
  simp [show q.header = Slot.high32 q.handle ||| 4294967296 from hd] at im0 im1 im2 im3 gw1 gw2 gw3
  have all : Located b s path ∧ trace b s path = start b s q ∧
      Cursor b s (roll b s path) q 0 ∧ (roll b s path).mem = booked s q := by
    simp [start,finish,path,Cursor,word,BitVec.ofNat_add,dest,record,offset,index,updated,security,booked,book,Preserved,Kept,trace,Located,roll,scalar,r64,address,accesses,instructions,
      PeerRelease.ARM64.accesses,State.setPC,State.setMem,State.writeReg64,State.readReg64,
      State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,ambient,allowed,
      ptr,arg,input,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,evalAddrMode,MemWidth.bytes,extendVal,
      e.start,e.running,e.code,logic,
      hi,hd,ht,hf,ha,coff,soff,gh,gc,testI,he,fl,us,gs,gr,testD,gf,testT,flagBit,gu,cap,im0,gw0,im1,gw1,im2,gw2,im3,gw3,carry,zOf,BitVec.add_comm (word q.geom.start)] <;> (intro i hi; simp [State.readReg64,RegFile.read,RegFile.write,keepReg i hi 0#5 (by decide),keepReg i hi 1#5 (by decide),keepReg i hi 2#5 (by decide),keepReg i hi 3#5 (by decide),keepReg i hi 4#5 (by decide),keepReg i hi 5#5 (by decide),keepReg i hi 6#5 (by decide),keepReg i hi 7#5 (by decide),keepReg i hi 8#5 (by decide)])
  exact ⟨_,all.2.1 ▸ all.1.run,all.2.2⟩

end Libp2p.OnConnected.ARM64
