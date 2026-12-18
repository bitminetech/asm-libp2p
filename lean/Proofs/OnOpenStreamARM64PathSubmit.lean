import Proofs.OnOpenStreamARM64Ranges
namespace Libp2p.OnOpenStream.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}

open StreamReset.ARM64 (widen thenWrite Kept)


@[simp] private theorem pathFin57 : (57:Fin 90).val = 57 := rfl
@[simp] private theorem pathFin58 : (58:Fin 90).val = 58 := rfl
@[simp] private theorem pathFin59 : (59:Fin 90).val = 59 := rfl
@[simp] private theorem pathFin60 : (60:Fin 90).val = 60 := rfl
@[simp] private theorem pathFin61 : (61:Fin 90).val = 61 := rfl
@[simp] private theorem pathFin62 : (62:Fin 90).val = 62 := rfl
@[simp] private theorem pathFin63 : (63:Fin 90).val = 63 := rfl
@[simp] private theorem pathFin64 : (64:Fin 90).val = 64 := rfl
@[simp] private theorem pathFin65 : (65:Fin 90).val = 65 := rfl

theorem stepSubmit (e : CallBoundary b s q) (d : Live s t (b+204))
    (mem : t.mem = m) (st : Stable (Rest s q) (spilled s) m)
    (sel : selected q) (c : Memory.read64 m (frame s+48) = conn q) (l : Memory.read64 m (frame s+56) = allocation q) (n : Memory.read64 m (frame s+64) = word q.count)  :
    ∃ v, Part b s q submitPath t v ∧ Live s v (b+7168) ∧
      v.mem = (pack s q.stream m) ∧ v.readReg64 .x0 = ptr s ∧ v.readReg64 .x1 = frame s+72 ∧ v.readReg64 .x2 = frame s+112 ∧ v.readReg64 .lr = (b+264) := by
  have im := loaded e (allChanges st)
  have fp := d.fp
  have align := spAlignedOf {s with sp := frame s} (by
    change (frame s).toNat % 16 = 0
    have := e.stackAlignment
    unfold frame; bv_omega)
  have grant48 := (grantStack e st 48 (by decide)).1
  have grant72 := (grantStack e st 72 (by decide)).2
  have st1 := packet st (conn q) 32 (by decide)
  have im1 := loaded e (allChanges st1)
  have grant80 := (grantStack e st1 80 (by decide)).2
  have st2 := packet st1 (3) 40 (by decide)
  have im2 := loaded e (allChanges st2)
  have grant24 := (grantStack e st2 24 (by decide)).1
  have read24 := keep24 e st2
  have eventR := (allChanges st2).2.1 _ _ (e.inputR 24 (by omega))
  have eventVal := (headerRead e st2 24 (by omega)).trans e.fields.tag
  have grant88 := (grantStack e st2 88 (by decide)).2
  have st3 := packet st2 (q.tag) 48 (by decide)
  have im3 := loaded e (allChanges st3)
  have grant56 := (grantStack e st3 56 (by decide)).1
  have read560 := readLater (a:=frame s) (m:=m) 56 72 (by decide) (by decide) (conn q)
  have read561 := readLater (a:=frame s) (m:=(Memory.write64 m (frame s+72) (conn q))) 56 80 (by decide) (by decide) (3)
  have read562 := readLater (a:=frame s) (m:=(Memory.write64 (Memory.write64 m (frame s+72) (conn q)) (frame s+80) (3))) 56 88 (by decide) (by decide) (q.tag)
  have grant96 := (grantStack e st3 96 (by decide)).2
  have st4 := packet st3 (allocation q) 56 (by decide)
  have im4 := loaded e (allChanges st4)
  have grant64 := (grantStack e st4 64 (by decide)).1
  have read640 := readLater (a:=frame s) (m:=m) 64 72 (by decide) (by decide) (conn q)
  have read641 := readLater (a:=frame s) (m:=(Memory.write64 m (frame s+72) (conn q))) 64 80 (by decide) (by decide) (3)
  have read642 := readLater (a:=frame s) (m:=(Memory.write64 (Memory.write64 m (frame s+72) (conn q)) (frame s+80) (3))) 64 88 (by decide) (by decide) (q.tag)
  have read643 := readLater (a:=frame s) (m:=(Memory.write64 (Memory.write64 (Memory.write64 m (frame s+72) (conn q)) (frame s+80) (3)) (frame s+88) (q.tag))) 64 96 (by decide) (by decide) (allocation q)
  have grant104 := (grantStack e st4 104 (by decide)).2
  have st5 := packet st4 (word q.count) 64 (by decide)
  have im5 := loaded e (allChanges st5)
  have grant16 := (grantStack e st5 16 (by decide)).1
  have read16 := keep16 e st5
  obtain ⟨_,tgt,tg,ls,ct⟩ := e.valid.app sel
  simp [conn,word,ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.spAligned,State.readReg64,RegFile.read,Reg.x29,Reg.lr] at grant48 c grant72 im1 grant80 im2 grant24 read24 eventR eventVal grant88 im3 grant56 l read560 read561 read562 grant96 im4 grant64 n read640 read641 read642 read643 grant104 im5 grant16 read16 tgt tg ls ct fp align im
  let v := roll b t submitPath
  have test : Located b t submitPath ∧ trace b t submitPath = submitPath.map (event b s q) ∧
      v.pc = (b+7168) ∧ v.status = .Running ∧ v.sp = frame s ∧ v.readReg64 .x29 = frame s ∧
      v.mem = (pack s q.stream m) ∧ v.readReg64 .x0 = ptr s ∧ v.readReg64 .x1 = frame s+72 ∧ v.readReg64 .x2 = frame s+112 ∧ v.readReg64 .lr = (b+264) := by
    simp [v,submitPath,d.pc,d.running,d.sp,mem,grant48,c,grant72,im1,grant80,im2,grant24,read24,eventR,eventVal,grant88,im3,grant56,l,read560,read561,read562,grant96,im4,grant64,n,read640,read641,read642,read643,grant104,im5,grant16,read16,tgt,tg,ls,ct,fp,align,im,pack,conn,
      Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.spAligned,word,logic]
  obtain ⟨loc,tr,pc,run,sp,fp,rest⟩ := test
  refine ⟨v,?_,⟨pc,run,sp,fp,?_,?_⟩,rest⟩
  · unfold Part
    rw [← tr]
    exact loc.run
  · rw [← d.env]; simp [ambient,v,submitPath,d.pc,d.running,d.sp,mem,grant48,c,grant72,im1,grant80,im2,grant24,read24,eventR,eventVal,grant88,im3,grant56,l,read560,read561,read562,grant96,im4,grant64,n,read640,read641,read642,read643,grant104,im5,grant16,read16,tgt,tg,ls,ct,fp,align,im,pack,conn,
      Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.spAligned,word,logic]
  · intro i hi ha hb hc
    have ne (j : BitVec 5) (hj : j.toNat < 16) : i ≠ j := by intro eq; subst i; omega
    rw [← d.regs i hi ha hb hc]; simp [ha,hb,hc,ne 0#5 (by decide),ne 1#5 (by decide),ne 2#5 (by decide),ne 3#5 (by decide),ne 4#5 (by decide),v,submitPath,d.pc,d.running,d.sp,mem,grant48,c,grant72,im1,grant80,im2,grant24,read24,eventR,eventVal,grant88,im3,grant56,l,read560,read561,read562,grant96,im4,grant64,n,read640,read641,read642,read643,grant104,im5,grant16,read16,tgt,tg,ls,ct,fp,align,im,pack,conn,
      Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.spAligned,word,logic]

end Libp2p.OnOpenStream.ARM64
