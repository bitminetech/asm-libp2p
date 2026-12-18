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

private theorem choose (a b : Word) :
    (if b.toNat < a.toNat then b else a) = least a b := by
  simp [least,BitVec.le_def]
  split <;> split <;> bv_omega

private theorem limit (a : Word) :
    (if 16384 < a.toNat then 16384#64 else a) = least a 16384#64 :=
  choose a 16384#64

theorem step_roomCall (e : Boundary r b s q initial) (c : Cursor) (h : Chunk) (xs : List Chunk) :
    Progress r b s q initial ⟨.roomCall h xs,c⟩ := by
  intro rs path ok t inv
  obtain ⟨st,agree,control⟩ := inv
  obtain ⟨pc,sp,live,⟨k1,k2,k3,k4,k5⟩,⟨conn,stream,output,state,flags,wire,ext⟩,ans⟩ := control
  have changeAll := allChanges st
  have im := loaded e changeAll
  have queue : c.queue = h::xs := ok.1
  have testOk : ¬q.window ≤ c.flight := ok.2
  try simp [needsClose,bit] at testOk
  have valid : Ready q c := e.valid _ _ path
  have branch : (q.window ≤ c.flight) = False := propext (iff_false_intro ok.2)
  have md : Metadata (read t.mem) (buffers s) q c := fields e path (by exact True.intro) agree
  have headAt := md.head
  obtain ⟨headEq,headNe,head8,head16⟩ := headFacts valid queue
  have flight := md.flight
  have window := md.window
  have lenAt := md.length h xs queue
  have sentAt := md.sent h xs queue
  have canCall := e.childCanonical (.room c.header)
  have linkW := e.linkW
  have grant0 := (e.stateRights _ (streamField q 88 (by decide) (by decide)).2).1
  have grant1 := (e.stateRights _ (stateField q 1288 (by decide) (by decide)).2).1
  have grant2 := (e.stateRights _ (streamField q 360 (by decide) (by decide)).2).1
  have grant3 := (e.stateRights _ head8.2).1
  have grant4 := (e.stateRights _ head16.2).1
  have grant5 := (e.stack 16 (by decide)).2
  have stable1 : Stable (rest s q) (spills s) (write t.mem (frame s+word 16) (available q c h)) := st.word (stackRest s q 16 (by decide) (by decide))
  have image1 := loaded e (allChanges stable1)
  have grant6 := (e.stateRights _ (stateField q 1504 (by decide) (by decide)).2).1
  have offsetAt := md.offset
  have skip1 := stateSkip e t.mem (available q c h) 1504 16 (stateField q 1504 (by decide) (by decide)) (by decide)
  have stable2 : Stable (rest s q) (spills s) (write (write t.mem (frame s+word 16) (available q c h)) (link s) (resume b (.roomCall h xs))) := stable1.word (fun a l => Or.inr (Or.inl (linkNested s a l)))
  have image2 := loaded e (allChanges stable2)
  have skip2 := linkSkip s (write t.mem (frame s+word 16) (available q c h)) (resume b (.roomCall h xs)) 0 (by decide)
  have skip3 := stackOther s t.mem (available q c h) 0 16 (by decide) (by decide) (by decide)
  have skip4 := linkSkip s (write t.mem (frame s+word 16) (available q c h)) (resume b (.roomCall h xs)) 8 (by decide)
  have skip5 := stackOther s t.mem (available q c h) 8 16 (by decide) (by decide) (by decide)
  have skip6 := linkSkip s (write t.mem (frame s+word 16) (available q c h)) (resume b (.roomCall h xs)) 16 (by decide)
  have skip7 := stored t.mem (frame s+word 16) (available q c h)
  have skip8 := stored (write t.mem (frame s+word 16) (available q c h)) (link s) (resume b (.roomCall h xs))
  have ev : word q.events + ptr s = ptr s + word q.events := BitVec.add_comm _ _
  have ev2 (d : Word) : word q.events + (ptr s + d) = ptr s + (word q.events + d) := by rw [← BitVec.add_assoc,ev,BitVec.add_assoc]
  simp [word,ptr,dst,arg,buffers,Addresses.stream,Addresses.pos,Addresses.events,location,
      Edge.src,Edge.dst,resume,BitVec.ofNat_add,BitVec.add_assoc,BitVec.sub_eq_add_neg,
      extra,answer,opened,bump,afterWrite,available,amount,read,write,ret,link,HeapFree.word,BitVec.ofNat_toNat,QEvent.Reservation.offset,QRoom.headerBytes,Cursor.pos,opening,closing,writing,reset,Invocation.first,Invocation.third,Addresses.body,instanceAt,context,second,third,target,qroomBase,stream_handleBase,chunk_takeBase,qeventBase,qresetBase,take] at conn stream output state flags wire pc sp live k1 k2 k3 k4 k5 im testOk headAt headEq headNe flight window lenAt sentAt canCall linkW grant0 grant1 grant2 grant3 grant4 grant5 image1 grant6 offsetAt skip1 image2 skip2 skip3 skip4 skip5 skip6 skip7 skip8 ev ev2
  let y := roll t (code q ⟨.roomCall h xs,c⟩)
  have test : Located b t (code q ⟨.roomCall h xs,c⟩) ∧
      trace t (code q ⟨.roomCall h xs,c⟩) = traceAt b (ptr s) (frame s) (arg s) (dst s) q ⟨.roomCall h xs,c⟩ ∧
      (∀ o ∈ traceAt b (ptr s) (frame s) (arg s) (dst s) q ⟨.roomCall h xs,c⟩, permits r o) ∧
      y.mem = (write (write t.mem (frame s+word 16) (available q c h)) (link s) (resume b (.roomCall h xs))) ∧
      kept s y ∧ registers s q y (Edge.dst q ⟨.roomCall h xs,c⟩) ∧
      Args (instanceAt b s q ⟨.roomCall h xs,c⟩ (Job.room c.header)) y ∧ packed (instanceAt b s q ⟨.roomCall h xs,c⟩ (Job.room c.header)) (read y.mem) (second (instanceAt b s q ⟨.roomCall h xs,c⟩ (Job.room c.header))) := by
    simp [y,code,event,traceAt,trace,Located,roll,Control,registers,kept,QReset.status,QEvent.status,
      word,ptr,dst,arg,buffers,Addresses.stream,Addresses.pos,Addresses.events,location,
      Edge.src,Edge.dst,resume,BitVec.ofNat_add,BitVec.add_assoc,BitVec.sub_eq_add_neg,
      extra,answer,opened,bump,afterWrite,available,amount,read,write,ret,link,
      effect,effectWith,again,load,store,callEffect,permits,offsets,Cpu.setReg,Regs.set,Regs.get,
      Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,
      OnStreamClose.X86_64.logic_e,OnStreamClose.X86_64.logic_ne,OnStreamClose.X86_64.eqFlag,
      OnStreamClose.X86_64.neFlag,ShellSize.X86_64.trunc_quad,Handle.X86_64.shift,Slot.X86_64.advanced,
      OnStreamClose.X86_64.zero,Cpu.push,Cpu.writeMem,Cpu.getXmm,instructions,sites,HeapFree.word,BitVec.ofNat_toNat,QEvent.Reservation.offset,QRoom.headerBytes,Cursor.pos,opening,closing,writing,reset,Invocation.first,Invocation.third,Addresses.body,instanceAt,context,second,third,target,qroomBase,stream_handleBase,chunk_takeBase,qeventBase,qresetBase,take,belowEq,select,choose,limit,available,amount,-BitVec.toNat_add,-BitVec.toNat_neg,-BitVec.toNat_ofNat,mask80,ne80,Args,packed,removeBase,d3,d4,d5,d24,d32,d80,d16384,trunc80,
      conn,stream,output,state,flags,wire,pc,sp,live,k1,k2,k3,k4,k5,im,testOk,branch,headAt,headEq,headNe,flight,window,lenAt,sentAt,canCall,linkW,grant0,grant1,grant2,grant3,grant4,grant5,image1,grant6,offsetAt,skip1,image2,skip2,skip3,skip4,skip5,skip6,skip7,skip8,ev,ev2]
  obtain ⟨loc,tr,perm,mem,ctrl⟩ := test
  have run : Segment r b t (traceAt b (ptr s) (frame s) (arg s) (dst s) q ⟨.roomCall h xs,c⟩) y := by
    rw [← tr]
    exact loc.run e.code (tr.symm ▸ perm)
  obtain ⟨keptY,regsY,argsY,packY⟩ := ctrl
  have stableY : Stable (rest s q) (spills s) y.mem := by rw [mem]; exact stable2
  have agreeY : Agree (scratch s) (beforeCall s q rs ⟨.roomCall h xs,c⟩) y.mem := by
    rw [mem,modelCall s q _ _ (Job.room c.header) ok rfl]
    exact ((agree.localStore (privateOf (stackStore s 16 (by decide))) (available q c h)).localStore (privateOf (fun a l => Or.inr (linkNested s a l))) (resume b (.roomCall h xs)))
  obtain ⟨u,child,next⟩ := continueCall e path ok (j:=(Job.room c.header)) rfl stableY keptY regsY argsY packY agreeY
  exact ⟨u,⟨y,run,child⟩,next⟩

end Libp2p.QuicEmit.X86_64
