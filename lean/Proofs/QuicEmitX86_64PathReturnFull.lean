import Proofs.OnStreamCloseX86_64Ready
import Proofs.PeerEvictX86_64Setup
import Proofs.QuicEmitX86_64Words
namespace Libp2p.QuicEmit.X86_64
open X86 hiding Region
open VarintPut.X86_64 (Region Observation)
open PeerRelease.X86_64 (Rights)

attribute [local instance] stream_handlePlacement
attribute [local instance] qresetPlacement


set_option maxRecDepth 18000
set_option maxHeartbeats 6500000
set_option linter.unusedSimpArgs false
open PeerEvict.X86_64 (Stable readStored)
open StreamQueue.X86_64 (weaken self)

variable {r : Rights} {b : Word} {s t u : Cpu} {q : Request} {initial : Cursor}
  {m n : Mem} {rs : List Record} {z : Spot} {P : Word → Prop}

theorem step_returnFull (e : Boundary r b s q initial) (c : Cursor) :
    Progress r b s q initial ⟨.returnFull,c⟩ := by
  intro rs path ok t inv
  obtain ⟨st,agree,control⟩ := inv
  obtain ⟨pc,sp,live,⟨k1,k2,k3,k4,k5⟩,⟨conn,stream,output,state,flags,wire,ext⟩,ans⟩ := control
  have changeAll := allChanges st
  have im := loaded e changeAll
  have valid : Ready q c := e.valid _ _ path
  have grant0 := e.outputWrite
  have stable1 : Stable (rest s q) (spills s) (write t.mem (dst s) 1) := st.word (fun _ g => Or.inr (Or.inr (Or.inr g)))
  have image1 := loaded e (allChanges stable1)
  have grant1 := (e.stack 0 (by decide)).1
  have skip1 := slotSkip e t.mem 1 0 (by decide)
  have grant2 := (e.stateRights _ (streamField q 24 (by decide) (by decide)).2).2
  have stable2 : Stable (rest s q) (spills s) (write (write t.mem (dst s) 1) (ptr s+word (q.slot+24)) c.flags) := stable1.word (stateWord s q (q.slot+24) (streamField q 24 (by decide) (by decide)))
  have image2 := loaded e (allChanges stable2)
  have grant3 := (e.stack 72 (by decide)).1
  have grant4 := (e.stack 80 (by decide)).1
  have grant5 := (e.stack 88 (by decide)).1
  have grant6 := (e.stack 96 (by decide)).1
  have grant7 := (e.stack 104 (by decide)).1
  have grant8 := (e.stack 112 (by decide)).1
  have grant9 := e.returnR
  obtain ⟨save112,save104,save96,save88,save80,save72⟩ := restored e stable2
  have retRead : read (write (write t.mem (dst s) 1) (ptr s+word (q.slot+24)) c.flags) s.regs.rsp = ret s :=
    readAside (sameCells (allChanges stable2)) (fun _ l h => (e.separate _ h).2 l)
  have canonicalRet := e.canonicalRet
  simp [word,ptr,dst,arg,buffers,Addresses.stream,Addresses.pos,Addresses.events,location,
      Edge.src,Edge.dst,resume,BitVec.ofNat_add,BitVec.add_assoc,BitVec.sub_eq_add_neg,
      extra,answer,opened,bump,afterWrite,read,write,ret,link,frame] at conn stream output state flags wire pc sp live k1 k2 k3 k4 k5 im ext grant0 image1 grant1 skip1 grant2 image2 grant3 grant4 grant5 grant6 grant7 grant8 grant9 save112 save104 save96 save88 save80 save72 retRead canonicalRet
  let y := roll t (code q ⟨.returnFull,c⟩)
  have test : Located b t (code q ⟨.returnFull,c⟩) ∧
      trace t (code q ⟨.returnFull,c⟩) = traceAt b (ptr s) (frame s) (arg s) (dst s) q ⟨.returnFull,c⟩ ∧
      (∀ o ∈ traceAt b (ptr s) (frame s) (arg s) (dst s) q ⟨.returnFull,c⟩, permits r o) ∧
      y.mem = (write (write t.mem (dst s) 1) (ptr s+word (q.slot+24)) c.flags) ∧
      y.regs.rax = 0 ∧ ChunkTake.X86_64.Preserved s y := by
    simp [y,code,event,traceAt,trace,Located,roll,Control,registers,kept,QReset.status,QEvent.status,
      word,ptr,dst,arg,buffers,Addresses.stream,Addresses.pos,Addresses.events,location,
      Edge.src,Edge.dst,resume,BitVec.ofNat_add,BitVec.add_assoc,BitVec.sub_eq_add_neg,
      extra,answer,opened,bump,afterWrite,read,write,ret,link,
      effect,effectWith,again,load,store,callEffect,permits,offsets,Cpu.setReg,Regs.set,Regs.get,
      Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,
      OnStreamClose.X86_64.logic_e,OnStreamClose.X86_64.logic_ne,OnStreamClose.X86_64.eqFlag,
      OnStreamClose.X86_64.neFlag,ShellSize.X86_64.trunc_quad,Handle.X86_64.shift,Slot.X86_64.advanced,
      OnStreamClose.X86_64.zero,Cpu.push,Cpu.writeMem,Cpu.getXmm,instructions,sites,frame,ChunkTake.X86_64.Preserved,ChunkTake.X86_64.Kept,ChunkTake.X86_64.ret,
      conn,stream,output,state,flags,wire,pc,sp,live,k1,k2,k3,k4,k5,im,ext,grant0,image1,grant1,skip1,grant2,image2,grant3,grant4,grant5,grant6,grant7,grant8,grant9,save112,save104,save96,save88,save80,save72,retRead,canonicalRet]
  obtain ⟨loc,tr,perm,mem,ctrl⟩ := test
  have run : Segment r b t (traceAt b (ptr s) (frame s) (arg s) (dst s) q ⟨.returnFull,c⟩) y := by
    rw [← tr]
    exact loc.run e.code (tr.symm ▸ perm)
  obtain ⟨status,preserved⟩ := ctrl
  refine ⟨y,⟨y,run,rfl⟩,⟨status,preserved,foot (by rw [mem]; exact stable2)⟩,?_⟩
  rw [mem,modelMove s q _ _ ok rfl]
  have same := ((agree.word (ptr s+word (q.slot+24)) c.flags).word (dst s) 1).chain
    (swapOutput e t.mem 1 c.flags _ (streamField q 24 (by decide) (by decide)))
  simpa only [edits,writer,buffers,Addresses.stream,word,BitVec.ofNat_add,BitVec.add_assoc] using same

end Libp2p.QuicEmit.X86_64
