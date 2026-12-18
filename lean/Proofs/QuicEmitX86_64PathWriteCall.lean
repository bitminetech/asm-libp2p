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

theorem step_writeCall (e : Boundary r b s q initial) (c : Cursor) (h : Chunk) (xs : List Chunk) :
    Progress r b s q initial ⟨.writeCall h xs,c⟩ := by
  intro rs path ok t inv
  obtain ⟨st,agree,control⟩ := inv
  obtain ⟨pc,sp,live,⟨k1,k2,k3,k4,k5⟩,⟨conn,stream,output,state,flags,wire,ext⟩,ans⟩ := control
  have changeAll := allChanges st
  have im := loaded e changeAll
  have queue : c.queue = h::xs := ok.1
  have testOk : ¬c.room ≤ 40 := ok.2
  try simp [needsClose,bit] at testOk
  have valid : Ready q c := e.valid _ _ path
  have branch : (c.room ≤ 40#64) = False := propext (iff_false_intro ok.2)
  have md : Metadata (read t.mem) (buffers s) q c := fields e path (by exact True.intro) agree
  have canCall := e.childCanonical (.reserve (writing q c h))
  have linkW := e.linkW
  have grant0 := (e.stack 32 (by decide)).1
  have grant1 := (e.stack 16 (by decide)).1
  have grant2 := (e.stack 16 (by decide)).2
  have stable1 : Stable (rest s q) (spills s) (write t.mem (frame s+word 16) (amount q c h)) := st.word (stackRest s q 16 (by decide) (by decide))
  have image1 := loaded e (allChanges stable1)
  have grant3 := (e.stack 32 (by decide)).2
  have stable2 : Stable (rest s q) (spills s) (write (write t.mem (frame s+word 16) (amount q c h)) (frame s+word 32) 4) := stable1.word (stackRest s q 32 (by decide) (by decide))
  have image2 := loaded e (allChanges stable2)
  have grant4 := (e.stack 40 (by decide)).2
  have stable3 : Stable (rest s q) (spills s) (write (write (write t.mem (frame s+word 16) (amount q c h)) (frame s+word 32) 4) (frame s+word 40) ((amount q c h+39) &&& (-8))) := stable2.word (stackRest s q 40 (by decide) (by decide))
  have image3 := loaded e (allChanges stable3)
  have grant5 := (e.stateRights _ (stateField q 1504 (by decide) (by decide)).2).1
  have offsetAt := md.offset
  have skip1 := stateSkip e (write (write t.mem (frame s+word 16) (amount q c h)) (frame s+word 32) 4) ((amount q c h+39) &&& (-8)) 1504 40 (stateField q 1504 (by decide) (by decide)) (by decide)
  have skip2 := stateSkip e (write t.mem (frame s+word 16) (amount q c h)) 4 1504 32 (stateField q 1504 (by decide) (by decide)) (by decide)
  have skip3 := stateSkip e t.mem (amount q c h) 1504 16 (stateField q 1504 (by decide) (by decide)) (by decide)
  have stable4 : Stable (rest s q) (spills s) (write (write (write (write t.mem (frame s+word 16) (amount q c h)) (frame s+word 32) 4) (frame s+word 40) ((amount q c h+39) &&& (-8))) (link s) (resume b (.writeCall h xs))) := stable3.word (fun a l => Or.inr (Or.inl (linkNested s a l)))
  have image4 := loaded e (allChanges stable4)
  have skip4 := linkSkip s (write (write (write t.mem (frame s+word 16) (amount q c h)) (frame s+word 32) 4) (frame s+word 40) ((amount q c h+39) &&& (-8))) (resume b (.writeCall h xs)) 0 (by decide)
  have skip5 := stackOther s (write (write t.mem (frame s+word 16) (amount q c h)) (frame s+word 32) 4) ((amount q c h+39) &&& (-8)) 0 40 (by decide) (by decide) (by decide)
  have skip6 := stackOther s (write t.mem (frame s+word 16) (amount q c h)) 4 0 32 (by decide) (by decide) (by decide)
  have skip7 := stackOther s t.mem (amount q c h) 0 16 (by decide) (by decide) (by decide)
  have skip8 := linkSkip s (write (write (write t.mem (frame s+word 16) (amount q c h)) (frame s+word 32) 4) (frame s+word 40) ((amount q c h+39) &&& (-8))) (resume b (.writeCall h xs)) 8 (by decide)
  have skip9 := stackOther s (write (write t.mem (frame s+word 16) (amount q c h)) (frame s+word 32) 4) ((amount q c h+39) &&& (-8)) 8 40 (by decide) (by decide) (by decide)
  have skip10 := stackOther s (write t.mem (frame s+word 16) (amount q c h)) 4 8 32 (by decide) (by decide) (by decide)
  have skip11 := stackOther s t.mem (amount q c h) 8 16 (by decide) (by decide) (by decide)
  have skip12 := linkSkip s (write (write (write t.mem (frame s+word 16) (amount q c h)) (frame s+word 32) 4) (frame s+word 40) ((amount q c h+39) &&& (-8))) (resume b (.writeCall h xs)) 16 (by decide)
  have skip13 := stackOther s (write (write t.mem (frame s+word 16) (amount q c h)) (frame s+word 32) 4) ((amount q c h+39) &&& (-8)) 16 40 (by decide) (by decide) (by decide)
  have skip14 := stackOther s (write t.mem (frame s+word 16) (amount q c h)) 4 16 32 (by decide) (by decide) (by decide)
  have skip15 := stored t.mem (frame s+word 16) (amount q c h)
  have skip16 := stored (write (write (write t.mem (frame s+word 16) (amount q c h)) (frame s+word 32) 4) (frame s+word 40) ((amount q c h+39) &&& (-8))) (link s) (resume b (.writeCall h xs))
  have skip17 := linkSkip s (write (write (write t.mem (frame s+word 16) (amount q c h)) (frame s+word 32) 4) (frame s+word 40) ((amount q c h+39) &&& (-8))) (resume b (.writeCall h xs)) 32 (by decide)
  have skip18 := stackOther s (write (write t.mem (frame s+word 16) (amount q c h)) (frame s+word 32) 4) ((amount q c h+39) &&& (-8)) 32 40 (by decide) (by decide) (by decide)
  have skip19 := stored (write t.mem (frame s+word 16) (amount q c h)) (frame s+word 32) 4
  have skip20 := linkSkip s (write (write (write t.mem (frame s+word 16) (amount q c h)) (frame s+word 32) 4) (frame s+word 40) ((amount q c h+39) &&& (-8))) (resume b (.writeCall h xs)) 40 (by decide)
  have skip21 := stored (write (write t.mem (frame s+word 16) (amount q c h)) (frame s+word 32) 4) (frame s+word 40) ((amount q c h+39) &&& (-8))
  have ev : word q.events + ptr s = ptr s + word q.events := BitVec.add_comm _ _
  have ev2 (d : Word) : word q.events + (ptr s + d) = ptr s + (word q.events + d) := by rw [← BitVec.add_assoc,ev,BitVec.add_assoc]
  simp [word,ptr,dst,arg,buffers,Addresses.stream,Addresses.pos,Addresses.events,location,
      Edge.src,Edge.dst,resume,BitVec.ofNat_add,BitVec.add_assoc,BitVec.sub_eq_add_neg,
      extra,answer,opened,bump,afterWrite,available,amount,read,write,ret,link,HeapFree.word,BitVec.ofNat_toNat,QEvent.Reservation.offset,QRoom.headerBytes,Cursor.pos,opening,closing,writing,reset,Invocation.first,Invocation.third,Addresses.body,instanceAt,context,second,third,target,qroomBase,stream_handleBase,chunk_takeBase,qeventBase,qresetBase,take] at conn stream output state flags wire pc sp live k1 k2 k3 k4 k5 im testOk ext ans canCall linkW grant0 grant1 grant2 image1 grant3 image2 grant4 image3 grant5 offsetAt skip1 skip2 skip3 image4 skip4 skip5 skip6 skip7 skip8 skip9 skip10 skip11 skip12 skip13 skip14 skip15 skip16 skip17 skip18 skip19 skip20 skip21 ev ev2
  let y := roll t (code q ⟨.writeCall h xs,c⟩)
  have test : Located b t (code q ⟨.writeCall h xs,c⟩) ∧
      trace t (code q ⟨.writeCall h xs,c⟩) = traceAt b (ptr s) (frame s) (arg s) (dst s) q ⟨.writeCall h xs,c⟩ ∧
      (∀ o ∈ traceAt b (ptr s) (frame s) (arg s) (dst s) q ⟨.writeCall h xs,c⟩, permits r o) ∧
      y.mem = (write (write (write (write t.mem (frame s+word 16) (amount q c h)) (frame s+word 32) 4) (frame s+word 40) ((amount q c h+39) &&& (-8))) (link s) (resume b (.writeCall h xs))) ∧
      kept s y ∧ registers s q y (Edge.dst q ⟨.writeCall h xs,c⟩) ∧
      Args (instanceAt b s q ⟨.writeCall h xs,c⟩ (Job.reserve (writing q c h))) y ∧ packed (instanceAt b s q ⟨.writeCall h xs,c⟩ (Job.reserve (writing q c h))) (read y.mem) (second (instanceAt b s q ⟨.writeCall h xs,c⟩ (Job.reserve (writing q c h)))) := by
    simp [y,code,event,traceAt,trace,Located,roll,Control,registers,kept,QReset.status,QEvent.status,
      word,ptr,dst,arg,buffers,Addresses.stream,Addresses.pos,Addresses.events,location,
      Edge.src,Edge.dst,resume,BitVec.ofNat_add,BitVec.add_assoc,BitVec.sub_eq_add_neg,
      extra,answer,opened,bump,afterWrite,available,amount,read,write,ret,link,
      effect,effectWith,again,load,store,callEffect,permits,offsets,Cpu.setReg,Regs.set,Regs.get,
      Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,
      OnStreamClose.X86_64.logic_e,OnStreamClose.X86_64.logic_ne,OnStreamClose.X86_64.eqFlag,
      OnStreamClose.X86_64.neFlag,ShellSize.X86_64.trunc_quad,Handle.X86_64.shift,Slot.X86_64.advanced,
      OnStreamClose.X86_64.zero,Cpu.push,Cpu.writeMem,Cpu.getXmm,instructions,sites,HeapFree.word,BitVec.ofNat_toNat,QEvent.Reservation.offset,QRoom.headerBytes,Cursor.pos,opening,closing,writing,reset,Invocation.first,Invocation.third,Addresses.body,instanceAt,context,second,third,target,qroomBase,stream_handleBase,chunk_takeBase,qeventBase,qresetBase,take,belowEq,select,choose,available,amount,-BitVec.toNat_add,-BitVec.toNat_neg,-BitVec.toNat_ofNat,mask80,ne80,Args,packed,removeBase,d3,d4,d5,d24,d32,d80,d16384,trunc80,
      conn,stream,output,state,flags,wire,pc,sp,live,k1,k2,k3,k4,k5,im,testOk,ext,ans,branch,canCall,linkW,grant0,grant1,grant2,image1,grant3,image2,grant4,image3,grant5,offsetAt,skip1,skip2,skip3,image4,skip4,skip5,skip6,skip7,skip8,skip9,skip10,skip11,skip12,skip13,skip14,skip15,skip16,skip17,skip18,skip19,skip20,skip21,ev,ev2]
  obtain ⟨loc,tr,perm,mem,ctrl⟩ := test
  have run : Segment r b t (traceAt b (ptr s) (frame s) (arg s) (dst s) q ⟨.writeCall h xs,c⟩) y := by
    rw [← tr]
    exact loc.run e.code (tr.symm ▸ perm)
  obtain ⟨keptY,regsY,argsY,packY⟩ := ctrl
  have stableY : Stable (rest s q) (spills s) y.mem := by rw [mem]; exact stable4
  have agreeY : Agree (scratch s) (beforeCall s q rs ⟨.writeCall h xs,c⟩) y.mem := by
    rw [mem,modelCall s q _ _ (Job.reserve (writing q c h)) ok rfl]
    exact ((((agree.localStore (privateOf (stackStore s 16 (by decide))) (amount q c h)).localStore (privateOf (stackStore s 32 (by decide))) 4).localStore (privateOf (stackStore s 40 (by decide))) ((amount q c h+39) &&& (-8))).localStore (privateOf (fun a l => Or.inr (linkNested s a l))) (resume b (.writeCall h xs)))
  obtain ⟨u,child,next⟩ := continueCall e path ok (j:=(Job.reserve (writing q c h))) rfl stableY keptY regsY argsY packY agreeY
  exact ⟨u,⟨y,run,child⟩,next⟩

end Libp2p.QuicEmit.X86_64
