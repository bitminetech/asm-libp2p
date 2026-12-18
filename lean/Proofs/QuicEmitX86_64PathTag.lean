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

theorem step_tag (e : Boundary r b s q initial) (c : Cursor) :
    Progress r b s q initial ⟨.tag,c⟩ := by
  intro rs path ok t inv
  obtain ⟨st,agree,control⟩ := inv
  obtain ⟨pc,sp,live,⟨k1,k2,k3,k4,k5⟩,⟨conn,stream,output,state,flags,wire,ext⟩,ans⟩ := control
  have changeAll := allChanges st
  have im := loaded e changeAll
  have canon := e.branches 251 (by decide)
  have testOk : (opening c).enough := ok
  try simp [needsClose,bit] at testOk
  have valid : Ready q c := e.valid _ _ path
  have space : 32 ≤ c.room.toNat := reserveSize valid (r:=(opening c)) rfl testOk
  have grant0 := (e.stack 48 (by decide)).1
  have grant1 := (e.stateRights _ (recordField valid 24 (by decide) (by omega)).2).2
  have stable1 : Stable (rest s q) (spills s) (write t.mem (ptr s+word (q.events+(c.pos+24))) q.tag) := st.word (stateWord s q (q.events+(c.pos+24)) (recordField valid 24 (by decide) (by omega)))
  have image1 := loaded e (allChanges stable1)
  have grant2 := (e.stack 0 (by decide)).1
  have skip1 := stackSkip e t.mem q.tag 0 (q.events+(c.pos+24)) (by decide) (recordField valid 24 (by decide) (by omega))
  have grant3 := (e.stack 0 (by decide)).2
  have stable2 : Stable (rest s q) (spills s) (write (write t.mem (ptr s+word (q.events+(c.pos+24))) q.tag) (frame s+word 0) (c.flags &&& (-3))) := stable1.word (stackRest s q 0 (by decide) (by decide))
  have image2 := loaded e (allChanges stable2)
  have skip2 := stored (write t.mem (ptr s+word (q.events+(c.pos+24))) q.tag) (frame s+word 0) (c.flags &&& (-3))
  have skip3 := stackOther s (write t.mem (ptr s+word (q.events+(c.pos+24))) q.tag) (c.flags &&& (-3)) 8 0 (by decide) (by decide) (by decide)
  have skip4 := stackSkip e t.mem q.tag 8 (q.events+(c.pos+24)) (by decide) (recordField valid 24 (by decide) (by omega))
  have ev : word q.events + ptr s = ptr s + word q.events := BitVec.add_comm _ _
  have ev2 (d : Word) : word q.events + (ptr s + d) = ptr s + (word q.events + d) := by rw [← BitVec.add_assoc,ev,BitVec.add_assoc]
  simp [word,ptr,dst,arg,buffers,Addresses.stream,Addresses.pos,Addresses.events,location,
      Edge.src,Edge.dst,resume,BitVec.ofNat_add,BitVec.add_assoc,BitVec.sub_eq_add_neg,
      extra,answer,opened,bump,afterWrite,read,write,ret,link,HeapFree.word,BitVec.ofNat_toNat,QEvent.Reservation.offset,QRoom.headerBytes,Cursor.pos,opening,closing,writing,reset,Invocation.first,Invocation.third,Addresses.body,instanceAt,context,second,third,target,qroomBase,stream_handleBase,chunk_takeBase,qeventBase,qresetBase,take] at conn stream output state flags wire pc sp live k1 k2 k3 k4 k5 im canon testOk ext ans grant0 grant1 image1 grant2 skip1 grant3 image2 skip2 skip3 skip4 ev ev2
  let y := roll t (code q ⟨.tag,c⟩)
  have test : Located b t (code q ⟨.tag,c⟩) ∧
      trace t (code q ⟨.tag,c⟩) = traceAt b (ptr s) (frame s) (arg s) (dst s) q ⟨.tag,c⟩ ∧
      (∀ o ∈ traceAt b (ptr s) (frame s) (arg s) (dst s) q ⟨.tag,c⟩, permits r o) ∧
      y.mem = (write (write t.mem (ptr s+word (q.events+(c.pos+24))) q.tag) (frame s+word 0) (c.flags &&& (-3))) ∧
      Control b s q (Edge.dst q ⟨.tag,c⟩) y := by
    simp [y,code,event,traceAt,trace,Located,roll,Control,registers,kept,QReset.status,QEvent.status,
      word,ptr,dst,arg,buffers,Addresses.stream,Addresses.pos,Addresses.events,location,
      Edge.src,Edge.dst,resume,BitVec.ofNat_add,BitVec.add_assoc,BitVec.sub_eq_add_neg,
      extra,answer,opened,bump,afterWrite,read,write,ret,link,
      effect,effectWith,again,load,store,callEffect,permits,offsets,Cpu.setReg,Regs.set,Regs.get,
      Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,
      OnStreamClose.X86_64.logic_e,OnStreamClose.X86_64.logic_ne,OnStreamClose.X86_64.eqFlag,
      OnStreamClose.X86_64.neFlag,ShellSize.X86_64.trunc_quad,Handle.X86_64.shift,Slot.X86_64.advanced,
      OnStreamClose.X86_64.zero,Cpu.push,Cpu.writeMem,Cpu.getXmm,instructions,sites,HeapFree.word,BitVec.ofNat_toNat,QEvent.Reservation.offset,QRoom.headerBytes,Cursor.pos,opening,closing,writing,reset,Invocation.first,Invocation.third,Addresses.body,instanceAt,context,second,third,target,qroomBase,stream_handleBase,chunk_takeBase,qeventBase,qresetBase,take,belowEq,select,mask80,ne80,Args,packed,removeBase,d3,d4,d5,d24,d32,d80,d16384,trunc80,
      conn,stream,output,state,flags,wire,pc,sp,live,k1,k2,k3,k4,k5,im,canon,testOk,ext,ans,grant0,grant1,image1,grant2,skip1,grant3,image2,skip2,skip3,skip4,ev,ev2]
  obtain ⟨loc,tr,perm,mem,ctrl⟩ := test
  have run : Segment r b t (traceAt b (ptr s) (frame s) (arg s) (dst s) q ⟨.tag,c⟩) y := by
    rw [← tr]
    exact loc.run e.code (tr.symm ▸ perm)
  refine ⟨y,⟨y,run,rfl⟩,?_,?_,ctrl⟩
  · rw [mem]; exact stable2
  · rw [mem,modelMove s q _ _ ok rfl]
    simpa only [edits,setup,writer,Addresses.stream,Addresses.pos,Addresses.events,buffers,word,BitVec.ofNat_add,BitVec.add_assoc] using ((agree.word (ptr s+word (q.events+(c.pos+24))) q.tag).localStore (privateOf (stackStore s 0 (by decide))) (c.flags &&& (-3)))

end Libp2p.QuicEmit.X86_64
