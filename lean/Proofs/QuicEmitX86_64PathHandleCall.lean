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

theorem step_handleCall (e : Boundary r b s q initial) (c : Cursor) :
    Progress r b s q initial ⟨.handleCall,c⟩ := by
  intro rs path ok t inv
  obtain ⟨st,agree,control⟩ := inv
  obtain ⟨pc,sp,live,⟨k1,k2,k3,k4,k5⟩,⟨conn,stream,output,state,flags,wire,ext⟩,ans⟩ := control
  have changeAll := allChanges st
  have im := loaded e changeAll
  have jump46 := e.branches 190 (by decide)
  have testOk : (opening c).enough := ok
  try simp [needsClose,bit] at testOk
  obtain ⟨status,receipt⟩ := ans
  have valid : Ready q c := e.valid _ _ path
  have md : Metadata (read t.mem) (buffers s) q c := fields e path (by exact True.intro) agree
  have space : 32 ≤ c.room.toNat := reserveSize valid (r:=(opening c)) rfl testOk
  have nonzero := recordNonzero valid (by omega) e.stateSpan
  have whereAt := receipt testOk
  have canCall := e.childCanonical (.handle)
  have linkW := e.linkW
  have grant0 := (e.stateRights _ (stateField q 1504 (by decide) (by decide)).2).1
  have offsetAt := md.offset
  have grant1 := (e.stack 48 (by decide)).1
  have grant2 := (e.stateRights _ (recordField valid 16 (by decide) (by omega)).2).2
  have stable1 : Stable (rest s q) (spills s) (write t.mem (ptr s+word (q.events+(c.pos+16))) q.conn) := st.word (stateWord s q (q.events+(c.pos+16)) (recordField valid 16 (by decide) (by omega)))
  have image1 := loaded e (allChanges stable1)
  have grant3 := (e.stack 40 (by decide)).2
  have stable2 : Stable (rest s q) (spills s) (write (write t.mem (ptr s+word (q.events+(c.pos+16))) q.conn) (frame s+word 40) (word q.slot)) := stable1.word (stackRest s q 40 (by decide) (by decide))
  have image2 := loaded e (allChanges stable2)
  have stable3 : Stable (rest s q) (spills s) (write (write (write t.mem (ptr s+word (q.events+(c.pos+16))) q.conn) (frame s+word 40) (word q.slot)) (link s) (resume b (.handleCall))) := stable2.word (fun a l => Or.inr (Or.inl (linkNested s a l)))
  have image3 := loaded e (allChanges stable3)
  have skip1 := linkSkip s (write (write t.mem (ptr s+word (q.events+(c.pos+16))) q.conn) (frame s+word 40) (word q.slot)) (resume b (.handleCall)) 0 (by decide)
  have skip2 := stackOther s (write t.mem (ptr s+word (q.events+(c.pos+16))) q.conn) (word q.slot) 0 40 (by decide) (by decide) (by decide)
  have skip3 := stackSkip e t.mem q.conn 0 (q.events+(c.pos+16)) (by decide) (recordField valid 16 (by decide) (by omega))
  have skip4 := linkSkip s (write (write t.mem (ptr s+word (q.events+(c.pos+16))) q.conn) (frame s+word 40) (word q.slot)) (resume b (.handleCall)) 8 (by decide)
  have skip5 := stackOther s (write t.mem (ptr s+word (q.events+(c.pos+16))) q.conn) (word q.slot) 8 40 (by decide) (by decide) (by decide)
  have skip6 := stackSkip e t.mem q.conn 8 (q.events+(c.pos+16)) (by decide) (recordField valid 16 (by decide) (by omega))
  have skip7 := stored (write (write t.mem (ptr s+word (q.events+(c.pos+16))) q.conn) (frame s+word 40) (word q.slot)) (link s) (resume b (.handleCall))
  have skip8 := linkSkip s (write (write t.mem (ptr s+word (q.events+(c.pos+16))) q.conn) (frame s+word 40) (word q.slot)) (resume b (.handleCall)) 40 (by decide)
  have skip9 := stored (write t.mem (ptr s+word (q.events+(c.pos+16))) q.conn) (frame s+word 40) (word q.slot)
  have ev : word q.events + ptr s = ptr s + word q.events := BitVec.add_comm _ _
  have ev2 (d : Word) : word q.events + (ptr s + d) = ptr s + (word q.events + d) := by rw [← BitVec.add_assoc,ev,BitVec.add_assoc]
  simp [word,ptr,dst,arg,buffers,Addresses.stream,Addresses.pos,Addresses.events,location,
      Edge.src,Edge.dst,resume,BitVec.ofNat_add,BitVec.add_assoc,BitVec.sub_eq_add_neg,
      extra,answer,opened,bump,afterWrite,read,write,ret,link,HeapFree.word,BitVec.ofNat_toNat,QEvent.Reservation.offset,QRoom.headerBytes,Cursor.pos,opening,closing,writing,reset,Invocation.first,Invocation.third,Addresses.body,instanceAt,context,second,third,target,qroomBase,stream_handleBase,chunk_takeBase,qeventBase,qresetBase,take] at conn stream output state flags wire pc sp live k1 k2 k3 k4 k5 im jump46 testOk status nonzero whereAt canCall linkW grant0 offsetAt grant1 grant2 image1 grant3 image2 image3 skip1 skip2 skip3 skip4 skip5 skip6 skip7 skip8 skip9 ev ev2
  let y := roll t (code q ⟨.handleCall,c⟩)
  have test : Located b t (code q ⟨.handleCall,c⟩) ∧
      trace t (code q ⟨.handleCall,c⟩) = traceAt b (ptr s) (frame s) (arg s) (dst s) q ⟨.handleCall,c⟩ ∧
      (∀ o ∈ traceAt b (ptr s) (frame s) (arg s) (dst s) q ⟨.handleCall,c⟩, permits r o) ∧
      y.mem = (write (write (write t.mem (ptr s+word (q.events+(c.pos+16))) q.conn) (frame s+word 40) (word q.slot)) (link s) (resume b (.handleCall))) ∧
      kept s y ∧ registers s q y (Edge.dst q ⟨.handleCall,c⟩) ∧
      Args (instanceAt b s q ⟨.handleCall,c⟩ (Job.handle)) y ∧ packed (instanceAt b s q ⟨.handleCall,c⟩ (Job.handle)) (read y.mem) (second (instanceAt b s q ⟨.handleCall,c⟩ (Job.handle))) := by
    simp [y,code,event,traceAt,trace,Located,roll,Control,registers,kept,QReset.status,QEvent.status,
      word,ptr,dst,arg,buffers,Addresses.stream,Addresses.pos,Addresses.events,location,
      Edge.src,Edge.dst,resume,BitVec.ofNat_add,BitVec.add_assoc,BitVec.sub_eq_add_neg,
      extra,answer,opened,bump,afterWrite,read,write,ret,link,
      effect,effectWith,again,load,store,callEffect,permits,offsets,Cpu.setReg,Regs.set,Regs.get,
      Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,
      OnStreamClose.X86_64.logic_e,OnStreamClose.X86_64.logic_ne,OnStreamClose.X86_64.eqFlag,
      OnStreamClose.X86_64.neFlag,ShellSize.X86_64.trunc_quad,Handle.X86_64.shift,Slot.X86_64.advanced,
      OnStreamClose.X86_64.zero,Cpu.push,Cpu.writeMem,Cpu.getXmm,instructions,sites,HeapFree.word,BitVec.ofNat_toNat,QEvent.Reservation.offset,QRoom.headerBytes,Cursor.pos,opening,closing,writing,reset,Invocation.first,Invocation.third,Addresses.body,instanceAt,context,second,third,target,qroomBase,stream_handleBase,chunk_takeBase,qeventBase,qresetBase,take,belowEq,select,mask80,ne80,Args,packed,removeBase,d3,d4,d5,d24,d32,d80,d16384,trunc80,
      conn,stream,output,state,flags,wire,pc,sp,live,k1,k2,k3,k4,k5,im,jump46,testOk,status,nonzero,whereAt,canCall,linkW,grant0,offsetAt,grant1,grant2,image1,grant3,image2,image3,skip1,skip2,skip3,skip4,skip5,skip6,skip7,skip8,skip9,ev,ev2]
  obtain ⟨loc,tr,perm,mem,ctrl⟩ := test
  have run : Segment r b t (traceAt b (ptr s) (frame s) (arg s) (dst s) q ⟨.handleCall,c⟩) y := by
    rw [← tr]
    exact loc.run e.code (tr.symm ▸ perm)
  obtain ⟨keptY,regsY,argsY,packY⟩ := ctrl
  have stableY : Stable (rest s q) (spills s) y.mem := by rw [mem]; exact stable3
  have agreeY : Agree (scratch s) (beforeCall s q rs ⟨.handleCall,c⟩) y.mem := by
    rw [mem,modelCall s q _ _ (Job.handle) ok rfl]
    simpa only [edits,setup,writer,Addresses.stream,Addresses.pos,Addresses.events,buffers,word,BitVec.ofNat_add,BitVec.add_assoc] using (((agree.word (ptr s+word (q.events+(c.pos+16))) q.conn).localStore (privateOf (stackStore s 40 (by decide))) (word q.slot)).localStore (privateOf (fun a l => Or.inr (linkNested s a l))) (resume b (.handleCall)))
  obtain ⟨u,child,next⟩ := continueCall e path ok (j:=(Job.handle)) rfl stableY keptY regsY argsY packY agreeY
  exact ⟨u,⟨y,run,child⟩,next⟩

end Libp2p.QuicEmit.X86_64
