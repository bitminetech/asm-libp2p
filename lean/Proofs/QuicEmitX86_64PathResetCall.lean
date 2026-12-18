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

theorem step_resetCall (e : Boundary r b s q initial) (c : Cursor) :
    Progress r b s q initial ⟨.resetCall,c⟩ := by
  intro rs path ok t inv
  obtain ⟨st,agree,control⟩ := inv
  obtain ⟨pc,sp,live,⟨k1,k2,k3,k4,k5⟩,⟨conn,stream,output,state,flags,wire,ext⟩,ans⟩ := control
  have changeAll := allChanges st
  have im := loaded e changeAll
  have testOk : q.wire ≠ 0 := ok
  try simp [needsClose,bit] at testOk
  have valid : Ready q c := e.valid _ _ path
  have md : Metadata (read t.mem) (buffers s) q c := fields e path (by exact True.intro) agree
  have canCall := e.childCanonical (.reset (reset q c))
  have linkW := e.linkW
  have grant0 := (e.stack 8 (by decide)).1
  have grant1 := (e.stateRights _ (stateField q 1504 (by decide) (by decide)).2).1
  have offsetAt := md.offset
  have stable1 : Stable (rest s q) (spills s) (write t.mem (link s) (resume b (.resetCall))) := st.word (fun a l => Or.inr (Or.inl (linkNested s a l)))
  have image1 := loaded e (allChanges stable1)
  have skip1 := linkSkip s t.mem (resume b (.resetCall)) 0 (by decide)
  have skip2 := linkSkip s t.mem (resume b (.resetCall)) 8 (by decide)
  have skip3 := stored t.mem (link s) (resume b (.resetCall))
  have ev : word q.events + ptr s = ptr s + word q.events := BitVec.add_comm _ _
  have ev2 (d : Word) : word q.events + (ptr s + d) = ptr s + (word q.events + d) := by rw [← BitVec.add_assoc,ev,BitVec.add_assoc]
  simp [word,ptr,dst,arg,buffers,Addresses.stream,Addresses.pos,Addresses.events,location,
      Edge.src,Edge.dst,resume,BitVec.ofNat_add,BitVec.add_assoc,BitVec.sub_eq_add_neg,
      extra,answer,opened,bump,afterWrite,read,write,ret,link,HeapFree.word,BitVec.ofNat_toNat,QEvent.Reservation.offset,QRoom.headerBytes,Cursor.pos,opening,closing,writing,reset,Invocation.first,Invocation.third,Addresses.body,instanceAt,context,second,third,target,qroomBase,stream_handleBase,chunk_takeBase,qeventBase,qresetBase,take] at conn stream output state flags wire pc sp live k1 k2 k3 k4 k5 im testOk canCall linkW grant0 grant1 offsetAt image1 skip1 skip2 skip3 ev ev2
  let y := roll t (code q ⟨.resetCall,c⟩)
  have test : Located b t (code q ⟨.resetCall,c⟩) ∧
      trace t (code q ⟨.resetCall,c⟩) = traceAt b (ptr s) (frame s) (arg s) (dst s) q ⟨.resetCall,c⟩ ∧
      (∀ o ∈ traceAt b (ptr s) (frame s) (arg s) (dst s) q ⟨.resetCall,c⟩, permits r o) ∧
      y.mem = (write t.mem (link s) (resume b (.resetCall))) ∧
      kept s y ∧ registers s q y (Edge.dst q ⟨.resetCall,c⟩) ∧
      Args (instanceAt b s q ⟨.resetCall,c⟩ (Job.reset (reset q c))) y ∧ packed (instanceAt b s q ⟨.resetCall,c⟩ (Job.reset (reset q c))) (read y.mem) (second (instanceAt b s q ⟨.resetCall,c⟩ (Job.reset (reset q c)))) := by
    simp [y,code,event,traceAt,trace,Located,roll,Control,registers,kept,QReset.status,QEvent.status,
      word,ptr,dst,arg,buffers,Addresses.stream,Addresses.pos,Addresses.events,location,
      Edge.src,Edge.dst,resume,BitVec.ofNat_add,BitVec.add_assoc,BitVec.sub_eq_add_neg,
      extra,answer,opened,bump,afterWrite,read,write,ret,link,
      effect,effectWith,again,load,store,callEffect,permits,offsets,Cpu.setReg,Regs.set,Regs.get,
      Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,
      OnStreamClose.X86_64.logic_e,OnStreamClose.X86_64.logic_ne,OnStreamClose.X86_64.eqFlag,
      OnStreamClose.X86_64.neFlag,ShellSize.X86_64.trunc_quad,Handle.X86_64.shift,Slot.X86_64.advanced,
      OnStreamClose.X86_64.zero,Cpu.push,Cpu.writeMem,Cpu.getXmm,instructions,sites,HeapFree.word,BitVec.ofNat_toNat,QEvent.Reservation.offset,QRoom.headerBytes,Cursor.pos,opening,closing,writing,reset,Invocation.first,Invocation.third,Addresses.body,instanceAt,context,second,third,target,qroomBase,stream_handleBase,chunk_takeBase,qeventBase,qresetBase,take,belowEq,select,mask80,ne80,Args,packed,removeBase,d3,d4,d5,d24,d32,d80,d16384,trunc80,
      conn,stream,output,state,flags,wire,pc,sp,live,k1,k2,k3,k4,k5,im,testOk,canCall,linkW,grant0,grant1,offsetAt,image1,skip1,skip2,skip3,ev,ev2]
  obtain ⟨loc,tr,perm,mem,ctrl⟩ := test
  have run : Segment r b t (traceAt b (ptr s) (frame s) (arg s) (dst s) q ⟨.resetCall,c⟩) y := by
    rw [← tr]
    exact loc.run e.code (tr.symm ▸ perm)
  obtain ⟨keptY,regsY,argsY,packY⟩ := ctrl
  have stableY : Stable (rest s q) (spills s) y.mem := by rw [mem]; exact stable1
  have agreeY : Agree (scratch s) (beforeCall s q rs ⟨.resetCall,c⟩) y.mem := by
    rw [mem,modelCall s q _ _ (Job.reset (reset q c)) ok rfl]
    exact (agree.localStore (privateOf (fun a l => Or.inr (linkNested s a l))) (resume b (.resetCall)))
  obtain ⟨u,child,next⟩ := continueCall e path ok (j:=(Job.reset (reset q c))) rfl stableY keptY regsY argsY packY agreeY
  exact ⟨u,⟨y,run,child⟩,next⟩

end Libp2p.QuicEmit.X86_64
