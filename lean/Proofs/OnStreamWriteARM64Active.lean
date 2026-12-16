import Proofs.OnStreamWriteARM64Select
namespace Libp2p.OnStreamWrite.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 2600000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}

open StreamReset.ARM64 (widen thenWrite Kept)
attribute [local instance] AppStream.ARM64.fixedPlacement AppStream.ARM64.fixedStream

theorem selectActive (e : CallBoundary b s q) (d : Live s t (b+28))
    (mem : t.mem = checked b s q) (nz : selected q ≠ 0) (openFlag : inactive q = 0#64) : Selection b s t q := by
  have st := restStack (checkedStable b s q) q
  have g := (grantStack e st 56 (by decide)).1
  have a := spAlignedOf t (by rw [d.sp]; have := e.stackAlignment; unfold frame; bv_omega)
  have im := loaded e (allChanges st)
  have value := checkedValue e

  have nonzero : BitVec.ofNat 64 (selected q) ≠ 0#64 := wordNZ e.valid nz
  have fg := (allChanges st).2.1 _ _ (e.flagsR nz)
  have f := flagWord e nz
  have r16 := (grantStack e st 16 (by decide)).1
  have r24 := (grantStack e st 24 (by decide)).1
  have x := keep16 e st
  have y := keep24 e st

  have k : Active q := ⟨nz,openFlag⟩
  have st' := restStack (markedStable b s q) q
  have im' := loaded e (allChanges st')
  have w := (grantStack e st 64 (by decide)).2
  have hh := (eventAt e (scratchWrites (checkedStable b s q)) 16 (by decide)).trans e.fields.1.1
  have hr := (allChanges st).2.1 _ _ e.handleR
  have cr := (allChanges st').2.1 _ _ e.countR
  have pr := (allChanges st').2.1 _ _ (e.pendingR k)
  have lr := (allChanges st').2.1 _ _ e.limitR
  obtain ⟨cnt,pend,lim⟩ := fresh e k

  have keepReg (i : BitVec 5) (hi : 16 ≤ i.toNat) (j : BitVec 5) (hj : j.toNat < 16) :
      i ≠ j := by intro eq; subst i; omega
  have stack := d.sp
  have fp := d.fp
  simp [State.spAligned,stack,marked,word,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
    State.readReg64,RegFile.read,Reg.x29] at fp g a im value fg f r16 r24 x y im' w hh hr cr pr lr cnt pend lim
  let path := selectPath q
  have loc : Located b t path ∧ trace b t path = path.map (event b s q) ∧
      (roll b t path).pc = resume b q ∧ (roll b t path).status = .Running ∧
      (roll b t path).sp = frame s ∧ (roll b t path).readReg64 .x29 = frame s ∧
      (roll b t path).mem = afterSelect b s q ∧ SelectArgs s (roll b t path) q := by
    by_cases hs : limit q < total q <;> simp [hs,path,selectPath,Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      resume,afterSelect,SelectArgs,Active,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,logic,above,State.spAligned,marked,word,
      show flags q &&& 40#64 = inactive q from rfl,show pending q + count q = total q from rfl,
      nz,openFlag,nonzero,g,a,im,value,fg,f,r16,r24,x,y,im',w,hh,hr,cr,pr,lr,cnt,pend,lim,show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega]
  obtain ⟨run,tr,pc,live,sp,fp',out,args⟩ := loc
  refine ⟨_,?_,⟨pc,live,sp,fp',?_,?_⟩,out,args⟩
  · unfold Part
    rw [← show trace b t (selectPath q) = _ from tr]
    exact run.run
  · refine Eq.trans ?_ d.env
    by_cases hs : limit q < total q <;> simp [hs,path,selectPath,roll,scalar,State.setPC,State.setMem,State.writeReg64,State.setPState,
      ambient,r64,address,State.readReg64,RegFile.read,RegFile.write,logic,above,show flags q &&& 40#64 = inactive q from rfl,show pending q + count q = total q from rfl,mem,stack,word,g,a,im,value,fg,f,r16,r24,x,y,im',w,hh,hr,cr,pr,lr,cnt,pend,lim,nz,openFlag,nonzero]
  · intro i hi ha hb hc
    refine Eq.trans ?_ (d.regs i hi ha hb hc)
    by_cases hs : limit q < total q <;> simp [hs,path,selectPath,roll,scalar,State.setPC,State.setMem,State.writeReg64,State.setPState,
      r64,address,State.readReg64,RegFile.read,RegFile.write,ha,hb,hc,
      keepReg i hi 0#5 (by decide),keepReg i hi 1#5 (by decide),keepReg i hi 2#5 (by decide),keepReg i hi 3#5 (by decide),keepReg i hi 4#5 (by decide),keepReg i hi 5#5 (by decide),keepReg i hi 6#5 (by decide),
      State.readReg64,RegFile.read,RegFile.write,logic,above,show flags q &&& 40#64 = inactive q from rfl,show pending q + count q = total q from rfl,mem,stack,word,g,a,im,value,fg,f,r16,r24,x,y,im',w,hh,hr,cr,pr,lr,cnt,pend,lim,nz,openFlag,nonzero]

end Libp2p.OnStreamWrite.ARM64
