import Proofs.OnOpenStreamARM64ReportFields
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


private theorem addressEq (out : Word) (q : Request) :
    out + BitVec.ofNat 64 q.offset + BitVec.ofNat 64 (q.used+32) - 32#64 =
      ShellEvent.dest out (action q) := by
  simp only [ShellEvent.dest,ShellEvent.Request.cursor,action,BitVec.ofNat_add]
  bv_omega
@[simp] private theorem pathFin76 : (76:Fin 90).val = 76 := rfl
@[simp] private theorem pathFin77 : (77:Fin 90).val = 77 := rfl
@[simp] private theorem pathFin78 : (78:Fin 90).val = 78 := rfl
@[simp] private theorem pathFin79 : (79:Fin 90).val = 79 := rfl
@[simp] private theorem pathFin80 : (80:Fin 90).val = 80 := rfl
@[simp] private theorem pathFin81 : (81:Fin 90).val = 81 := rfl
@[simp] private theorem pathFin82 : (82:Fin 90).val = 82 := rfl
@[simp] private theorem pathFin83 : (83:Fin 90).val = 83 := rfl
@[simp] private theorem pathFin84 : (84:Fin 90).val = 84 := rfl
@[simp] private theorem pathFin85 : (85:Fin 90).val = 85 := rfl
@[simp] private theorem pathFin86 : (86:Fin 90).val = 86 := rfl

theorem stepReport (e : CallBoundary b s q) (d : Live s t (b+304))
    (mem : t.mem = m) (st : Stable (Rest s q) (spilled s) m)
    (fit : ShellEvent.Fits (action q)) (reason : Word)
    (offset : Memory.read64 m (out s+8) = word q.offset)
    (count : Memory.read64 m (out s+16) = word (q.used+32))
    (why : Memory.read64 m (frame s+40) = reason)  :
    ∃ v, Part b s q reportPath t v ∧ Live s v (b+348) ∧
      v.mem = (Memory.write64 (Memory.write64 m (ShellEvent.dest (out s) (action q)+16) q.tag) (ShellEvent.dest (out s) (action q)+24) reason) := by
  have im := loaded e (allChanges st)
  have fp := d.fp
  have align := spAlignedOf {s with sp := frame s} (by
    change (frame s).toNat % 16 = 0
    have := e.stackAlignment
    unfold frame; bv_omega)
  have grant32 := (grantStack e st 32 (by decide)).1
  have read32 := keep32 e st
  obtain ⟨first,bound,_⟩ := actionSpan e.valid fit
  have grantAct8 := (allChanges st).2.1 _ _ (e.actionAccess 8 (by omega)).1
  have grantAct16 := (allChanges st).2.1 _ _ (e.actionAccess 16 (by omega)).1
  have grant24 := (grantStack e st 24 (by decide)).1
  have read24 := keep24 e st
  have eventR := (allChanges st).2.1 _ _ (e.inputR 24 (by omega))
  have eventVal := (headerRead e st 24 (by omega)).trans e.fields.tag
  have gw1 := ((allChanges st).2.2.1 _ _).trans (actionGrant e fit 16 (by decide))
  have st1 := actionStore e.valid fit st 16 (by decide) q.tag
  have img1 := loaded e (allChanges st1)
  have grant40 := (grantStack e st1 40 (by decide)).1
  have preserve := (holdReport (m:=m) e fit 16 (by decide) q.tag).trans why
  have gw2 := ((allChanges st1).2.2.1 _ _).trans (actionGrant e fit 24 (by decide))
  simp [word,ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.spAligned,State.readReg64,RegFile.read,Reg.x29,Reg.lr] at grant32 read32 grantAct8 grantAct16 grant24 read24 eventR eventVal gw1 img1 grant40 preserve gw2 offset count fp align im
  let v := roll b t reportPath
  have test : Located b t reportPath ∧ trace b t reportPath = reportPath.map (event b s q) ∧
      v.pc = (b+348) ∧ v.status = .Running ∧ v.sp = frame s ∧ v.readReg64 .x29 = frame s ∧
      v.mem = (Memory.write64 (Memory.write64 m (ShellEvent.dest (out s) (action q)+16) q.tag) (ShellEvent.dest (out s) (action q)+24) reason) := by
    simp [v,reportPath,d.pc,d.running,d.sp,mem,grant32,read32,grantAct8,grantAct16,grant24,read24,eventR,eventVal,gw1,img1,grant40,preserve,gw2,offset,count,fp,align,im,addressEq,
      Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.spAligned,word,logic]
  obtain ⟨loc,tr,pc,run,sp,fp,rest⟩ := test
  refine ⟨v,?_,⟨pc,run,sp,fp,?_,?_⟩,rest⟩
  · unfold Part
    rw [← tr]
    exact loc.run
  · rw [← d.env]; simp [ambient,v,reportPath,d.pc,d.running,d.sp,mem,grant32,read32,grantAct8,grantAct16,grant24,read24,eventR,eventVal,gw1,img1,grant40,preserve,gw2,offset,count,fp,align,im,addressEq,
      Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.spAligned,word,logic]
  · intro i hi ha hb hc
    have ne (j : BitVec 5) (hj : j.toNat < 16) : i ≠ j := by intro eq; subst i; omega
    rw [← d.regs i hi ha hb hc]; simp [ha,hb,hc,ne 1#5 (by decide),ne 3#5 (by decide),ne 4#5 (by decide),ne 5#5 (by decide),ne 6#5 (by decide),v,reportPath,d.pc,d.running,d.sp,mem,grant32,read32,grantAct8,grantAct16,grant24,read24,eventR,eventVal,gw1,img1,grant40,preserve,gw2,offset,count,fp,align,im,addressEq,
      Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.spAligned,word,logic]

end Libp2p.OnOpenStream.ARM64
