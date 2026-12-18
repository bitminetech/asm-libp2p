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

theorem step_takeCall (e : Boundary r b s q initial) (c : Cursor) (h : Chunk) (xs : List Chunk) :
    Progress r b s q initial ⟨.takeCall h xs,c⟩ := by
  intro rs path ok t inv
  obtain ⟨st,agree,control⟩ := inv
  obtain ⟨pc,sp,live,⟨k1,k2,k3,k4,k5⟩,⟨conn,stream,output,state,flags,wire,ext⟩,ans⟩ := control
  have changeAll := allChanges st
  have im := loaded e changeAll
  have jump105 := e.branches 459 (by decide)
  have queue : c.queue = h::xs := ok.1
  have testOk : ¬c.room ≤ 40 ∧ (writing q c h).enough := ok.2
  try simp [needsClose,bit] at testOk
  obtain ⟨ok1,ok2⟩ := testOk
  obtain ⟨status,receipt⟩ := ans
  have valid : Ready q c := e.valid _ _ path
  have md : Metadata (read t.mem) (buffers s) q c := fields e path (by exact True.intro) agree
  have headAt := md.head
  obtain ⟨headEq,headNe,head8,head16⟩ := headFacts valid queue
  have space : 32 ≤ c.room.toNat := by
    have he : 40 < c.room.toNat := ok1
    omega
  have nonzero := recordNonzero valid (by omega) e.stateSpan
  have whereAt := receipt ok2
  obtain ⟨shift0,payload⟩ := payloadMask valid e.align
  have canCall := e.childCanonical (.consume (writing q c h) (take q c h))
  have linkW := e.linkW
  have grant0 := (e.stateRights _ (stateField q 1504 (by decide) (by decide)).2).1
  have offsetAt := md.offset
  have grant1 := (e.stack 48 (by decide)).1
  have grant2 := (e.stack 8 (by decide)).1
  have grant3 := (e.stateRights _ (recordField valid 16 (by decide) (by omega)).2).2
  have stable1 : Stable (rest s q) (spills s) (write t.mem (ptr s+word (q.events+(c.pos+16))) q.wire) := st.word (stateWord s q (q.events+(c.pos+16)) (recordField valid 16 (by decide) (by omega)))
  have image1 := loaded e (allChanges stable1)
  have grant4 := (e.stack 16 (by decide)).1
  have skip1 := stackSkip e t.mem q.wire 16 (q.events+(c.pos+16)) (by decide) (recordField valid 16 (by decide) (by omega))
  have grant5 := (e.stateRights _ (recordField valid 24 (by decide) (by omega)).2).2
  have stable2 : Stable (rest s q) (spills s) (write (write t.mem (ptr s+word (q.events+(c.pos+16))) q.wire) (ptr s+word (q.events+(c.pos+24))) (amount q c h)) := stable1.word (stateWord s q (q.events+(c.pos+24)) (recordField valid 24 (by decide) (by omega)))
  have image2 := loaded e (allChanges stable2)
  have grant6 := (e.stack 16 (by decide)).1
  have skip2 := stackSkip e (write t.mem (ptr s+word (q.events+(c.pos+16))) q.wire) (amount q c h) 16 (q.events+(c.pos+24)) (by decide) (recordField valid 24 (by decide) (by omega))
  have grant7 := (e.stateRights _ (streamField q 88 (by decide) (by decide)).2).1
  have skip3 := stateOther e (write t.mem (ptr s+word (q.events+(c.pos+16))) q.wire) (amount q c h) (q.slot+88) (q.events+(c.pos+24)) (streamField q 88 (by decide) (by decide)) (recordField valid 24 (by decide) (by omega)) (.inl (apartHead valid 24))
  have skip4 := stateOther e t.mem q.wire (q.slot+88) (q.events+(c.pos+16)) (streamField q 88 (by decide) (by decide)) (recordField valid 16 (by decide) (by omega)) (.inl (apartHead valid 16))
  have grant8 := (e.stack 32 (by decide)).2
  have stable3 : Stable (rest s q) (spills s) (write (write (write t.mem (ptr s+word (q.events+(c.pos+16))) q.wire) (ptr s+word (q.events+(c.pos+24))) (amount q c h)) (frame s+word 32) h.heap.offset) := stable2.word (stackRest s q 32 (by decide) (by decide))
  have image3 := loaded e (allChanges stable3)
  have grant9 := (e.stack 40 (by decide)).2
  have stable4 : Stable (rest s q) (spills s) (write (write (write (write t.mem (ptr s+word (q.events+(c.pos+16))) q.wire) (ptr s+word (q.events+(c.pos+24))) (amount q c h)) (frame s+word 32) h.heap.offset) (frame s+word 40) (amount q c h)) := stable3.word (stackRest s q 40 (by decide) (by decide))
  have image4 := loaded e (allChanges stable4)
  have grant10 := (e.stack 48 (by decide)).2
  have stable5 : Stable (rest s q) (spills s) (write (write (write (write (write t.mem (ptr s+word (q.events+(c.pos+16))) q.wire) (ptr s+word (q.events+(c.pos+24))) (amount q c h)) (frame s+word 32) h.heap.offset) (frame s+word 40) (amount q c h)) (frame s+word 48) (word q.slot)) := stable4.word (stackRest s q 48 (by decide) (by decide))
  have image5 := loaded e (allChanges stable5)
  have grant11 := (e.stack 56 (by decide)).2
  have stable6 : Stable (rest s q) (spills s) (write (write (write (write (write (write t.mem (ptr s+word (q.events+(c.pos+16))) q.wire) (ptr s+word (q.events+(c.pos+24))) (amount q c h)) (frame s+word 32) h.heap.offset) (frame s+word 40) (amount q c h)) (frame s+word 48) (word q.slot)) (frame s+word 56) 0) := stable5.word (stackRest s q 56 (by decide) (by decide))
  have image6 := loaded e (allChanges stable6)
  have stable7 : Stable (rest s q) (spills s) (write (write (write (write (write (write (write t.mem (ptr s+word (q.events+(c.pos+16))) q.wire) (ptr s+word (q.events+(c.pos+24))) (amount q c h)) (frame s+word 32) h.heap.offset) (frame s+word 40) (amount q c h)) (frame s+word 48) (word q.slot)) (frame s+word 56) 0) (link s) (resume b (.takeCall h xs))) := stable6.word (fun a l => Or.inr (Or.inl (linkNested s a l)))
  have image7 := loaded e (allChanges stable7)
  have skip5 := linkSkip s (write (write (write (write (write (write t.mem (ptr s+word (q.events+(c.pos+16))) q.wire) (ptr s+word (q.events+(c.pos+24))) (amount q c h)) (frame s+word 32) h.heap.offset) (frame s+word 40) (amount q c h)) (frame s+word 48) (word q.slot)) (frame s+word 56) 0) (resume b (.takeCall h xs)) 0 (by decide)
  have skip6 := stackOther s (write (write (write (write (write t.mem (ptr s+word (q.events+(c.pos+16))) q.wire) (ptr s+word (q.events+(c.pos+24))) (amount q c h)) (frame s+word 32) h.heap.offset) (frame s+word 40) (amount q c h)) (frame s+word 48) (word q.slot)) 0 0 56 (by decide) (by decide) (by decide)
  have skip7 := stackOther s (write (write (write (write t.mem (ptr s+word (q.events+(c.pos+16))) q.wire) (ptr s+word (q.events+(c.pos+24))) (amount q c h)) (frame s+word 32) h.heap.offset) (frame s+word 40) (amount q c h)) (word q.slot) 0 48 (by decide) (by decide) (by decide)
  have skip8 := stackOther s (write (write (write t.mem (ptr s+word (q.events+(c.pos+16))) q.wire) (ptr s+word (q.events+(c.pos+24))) (amount q c h)) (frame s+word 32) h.heap.offset) (amount q c h) 0 40 (by decide) (by decide) (by decide)
  have skip9 := stackOther s (write (write t.mem (ptr s+word (q.events+(c.pos+16))) q.wire) (ptr s+word (q.events+(c.pos+24))) (amount q c h)) h.heap.offset 0 32 (by decide) (by decide) (by decide)
  have skip10 := stackSkip e (write t.mem (ptr s+word (q.events+(c.pos+16))) q.wire) (amount q c h) 0 (q.events+(c.pos+24)) (by decide) (recordField valid 24 (by decide) (by omega))
  have skip11 := stackSkip e t.mem q.wire 0 (q.events+(c.pos+16)) (by decide) (recordField valid 16 (by decide) (by omega))
  have skip12 := linkSkip s (write (write (write (write (write (write t.mem (ptr s+word (q.events+(c.pos+16))) q.wire) (ptr s+word (q.events+(c.pos+24))) (amount q c h)) (frame s+word 32) h.heap.offset) (frame s+word 40) (amount q c h)) (frame s+word 48) (word q.slot)) (frame s+word 56) 0) (resume b (.takeCall h xs)) 8 (by decide)
  have skip13 := stackOther s (write (write (write (write (write t.mem (ptr s+word (q.events+(c.pos+16))) q.wire) (ptr s+word (q.events+(c.pos+24))) (amount q c h)) (frame s+word 32) h.heap.offset) (frame s+word 40) (amount q c h)) (frame s+word 48) (word q.slot)) 0 8 56 (by decide) (by decide) (by decide)
  have skip14 := stackOther s (write (write (write (write t.mem (ptr s+word (q.events+(c.pos+16))) q.wire) (ptr s+word (q.events+(c.pos+24))) (amount q c h)) (frame s+word 32) h.heap.offset) (frame s+word 40) (amount q c h)) (word q.slot) 8 48 (by decide) (by decide) (by decide)
  have skip15 := stackOther s (write (write (write t.mem (ptr s+word (q.events+(c.pos+16))) q.wire) (ptr s+word (q.events+(c.pos+24))) (amount q c h)) (frame s+word 32) h.heap.offset) (amount q c h) 8 40 (by decide) (by decide) (by decide)
  have skip16 := stackOther s (write (write t.mem (ptr s+word (q.events+(c.pos+16))) q.wire) (ptr s+word (q.events+(c.pos+24))) (amount q c h)) h.heap.offset 8 32 (by decide) (by decide) (by decide)
  have skip17 := stackSkip e (write t.mem (ptr s+word (q.events+(c.pos+16))) q.wire) (amount q c h) 8 (q.events+(c.pos+24)) (by decide) (recordField valid 24 (by decide) (by omega))
  have skip18 := stackSkip e t.mem q.wire 8 (q.events+(c.pos+16)) (by decide) (recordField valid 16 (by decide) (by omega))
  have skip19 := linkSkip s (write (write (write (write (write (write t.mem (ptr s+word (q.events+(c.pos+16))) q.wire) (ptr s+word (q.events+(c.pos+24))) (amount q c h)) (frame s+word 32) h.heap.offset) (frame s+word 40) (amount q c h)) (frame s+word 48) (word q.slot)) (frame s+word 56) 0) (resume b (.takeCall h xs)) 16 (by decide)
  have skip20 := stackOther s (write (write (write (write (write t.mem (ptr s+word (q.events+(c.pos+16))) q.wire) (ptr s+word (q.events+(c.pos+24))) (amount q c h)) (frame s+word 32) h.heap.offset) (frame s+word 40) (amount q c h)) (frame s+word 48) (word q.slot)) 0 16 56 (by decide) (by decide) (by decide)
  have skip21 := stackOther s (write (write (write (write t.mem (ptr s+word (q.events+(c.pos+16))) q.wire) (ptr s+word (q.events+(c.pos+24))) (amount q c h)) (frame s+word 32) h.heap.offset) (frame s+word 40) (amount q c h)) (word q.slot) 16 48 (by decide) (by decide) (by decide)
  have skip22 := stackOther s (write (write (write t.mem (ptr s+word (q.events+(c.pos+16))) q.wire) (ptr s+word (q.events+(c.pos+24))) (amount q c h)) (frame s+word 32) h.heap.offset) (amount q c h) 16 40 (by decide) (by decide) (by decide)
  have skip23 := stackOther s (write (write t.mem (ptr s+word (q.events+(c.pos+16))) q.wire) (ptr s+word (q.events+(c.pos+24))) (amount q c h)) h.heap.offset 16 32 (by decide) (by decide) (by decide)
  have skip24 := stored (write (write (write (write (write (write t.mem (ptr s+word (q.events+(c.pos+16))) q.wire) (ptr s+word (q.events+(c.pos+24))) (amount q c h)) (frame s+word 32) h.heap.offset) (frame s+word 40) (amount q c h)) (frame s+word 48) (word q.slot)) (frame s+word 56) 0) (link s) (resume b (.takeCall h xs))
  have skip25 := linkSkip s (write (write (write (write (write (write t.mem (ptr s+word (q.events+(c.pos+16))) q.wire) (ptr s+word (q.events+(c.pos+24))) (amount q c h)) (frame s+word 32) h.heap.offset) (frame s+word 40) (amount q c h)) (frame s+word 48) (word q.slot)) (frame s+word 56) 0) (resume b (.takeCall h xs)) 32 (by decide)
  have skip26 := stackOther s (write (write (write (write (write t.mem (ptr s+word (q.events+(c.pos+16))) q.wire) (ptr s+word (q.events+(c.pos+24))) (amount q c h)) (frame s+word 32) h.heap.offset) (frame s+word 40) (amount q c h)) (frame s+word 48) (word q.slot)) 0 32 56 (by decide) (by decide) (by decide)
  have skip27 := stackOther s (write (write (write (write t.mem (ptr s+word (q.events+(c.pos+16))) q.wire) (ptr s+word (q.events+(c.pos+24))) (amount q c h)) (frame s+word 32) h.heap.offset) (frame s+word 40) (amount q c h)) (word q.slot) 32 48 (by decide) (by decide) (by decide)
  have skip28 := stackOther s (write (write (write t.mem (ptr s+word (q.events+(c.pos+16))) q.wire) (ptr s+word (q.events+(c.pos+24))) (amount q c h)) (frame s+word 32) h.heap.offset) (amount q c h) 32 40 (by decide) (by decide) (by decide)
  have skip29 := stored (write (write t.mem (ptr s+word (q.events+(c.pos+16))) q.wire) (ptr s+word (q.events+(c.pos+24))) (amount q c h)) (frame s+word 32) h.heap.offset
  have skip30 := linkSkip s (write (write (write (write (write (write t.mem (ptr s+word (q.events+(c.pos+16))) q.wire) (ptr s+word (q.events+(c.pos+24))) (amount q c h)) (frame s+word 32) h.heap.offset) (frame s+word 40) (amount q c h)) (frame s+word 48) (word q.slot)) (frame s+word 56) 0) (resume b (.takeCall h xs)) 40 (by decide)
  have skip31 := stackOther s (write (write (write (write (write t.mem (ptr s+word (q.events+(c.pos+16))) q.wire) (ptr s+word (q.events+(c.pos+24))) (amount q c h)) (frame s+word 32) h.heap.offset) (frame s+word 40) (amount q c h)) (frame s+word 48) (word q.slot)) 0 40 56 (by decide) (by decide) (by decide)
  have skip32 := stackOther s (write (write (write (write t.mem (ptr s+word (q.events+(c.pos+16))) q.wire) (ptr s+word (q.events+(c.pos+24))) (amount q c h)) (frame s+word 32) h.heap.offset) (frame s+word 40) (amount q c h)) (word q.slot) 40 48 (by decide) (by decide) (by decide)
  have skip33 := stored (write (write (write t.mem (ptr s+word (q.events+(c.pos+16))) q.wire) (ptr s+word (q.events+(c.pos+24))) (amount q c h)) (frame s+word 32) h.heap.offset) (frame s+word 40) (amount q c h)
  have skip34 := linkSkip s (write (write (write (write (write (write t.mem (ptr s+word (q.events+(c.pos+16))) q.wire) (ptr s+word (q.events+(c.pos+24))) (amount q c h)) (frame s+word 32) h.heap.offset) (frame s+word 40) (amount q c h)) (frame s+word 48) (word q.slot)) (frame s+word 56) 0) (resume b (.takeCall h xs)) 48 (by decide)
  have skip35 := stackOther s (write (write (write (write (write t.mem (ptr s+word (q.events+(c.pos+16))) q.wire) (ptr s+word (q.events+(c.pos+24))) (amount q c h)) (frame s+word 32) h.heap.offset) (frame s+word 40) (amount q c h)) (frame s+word 48) (word q.slot)) 0 48 56 (by decide) (by decide) (by decide)
  have skip36 := stored (write (write (write (write t.mem (ptr s+word (q.events+(c.pos+16))) q.wire) (ptr s+word (q.events+(c.pos+24))) (amount q c h)) (frame s+word 32) h.heap.offset) (frame s+word 40) (amount q c h)) (frame s+word 48) (word q.slot)
  have skip37 := linkSkip s (write (write (write (write (write (write t.mem (ptr s+word (q.events+(c.pos+16))) q.wire) (ptr s+word (q.events+(c.pos+24))) (amount q c h)) (frame s+word 32) h.heap.offset) (frame s+word 40) (amount q c h)) (frame s+word 48) (word q.slot)) (frame s+word 56) 0) (resume b (.takeCall h xs)) 56 (by decide)
  have skip38 := stored (write (write (write (write (write t.mem (ptr s+word (q.events+(c.pos+16))) q.wire) (ptr s+word (q.events+(c.pos+24))) (amount q c h)) (frame s+word 32) h.heap.offset) (frame s+word 40) (amount q c h)) (frame s+word 48) (word q.slot)) (frame s+word 56) 0
  have ev : word q.events + ptr s = ptr s + word q.events := BitVec.add_comm _ _
  have ev2 (d : Word) : word q.events + (ptr s + d) = ptr s + (word q.events + d) := by rw [← BitVec.add_assoc,ev,BitVec.add_assoc]
  simp [word,ptr,dst,arg,buffers,Addresses.stream,Addresses.pos,Addresses.events,location,
      Edge.src,Edge.dst,resume,BitVec.ofNat_add,BitVec.add_assoc,BitVec.sub_eq_add_neg,
      extra,answer,opened,bump,afterWrite,read,write,ret,link,HeapFree.word,BitVec.ofNat_toNat,QEvent.Reservation.offset,QRoom.headerBytes,Cursor.pos,opening,closing,writing,reset,Invocation.first,Invocation.third,Addresses.body,instanceAt,context,second,third,target,qroomBase,stream_handleBase,chunk_takeBase,qeventBase,qresetBase,take] at conn stream output state flags wire pc sp live k1 k2 k3 k4 k5 im jump105 ok1 ok2 status ext headAt headEq headNe nonzero whereAt shift0 payload canCall linkW grant0 offsetAt grant1 grant2 grant3 image1 grant4 skip1 grant5 image2 grant6 skip2 grant7 skip3 skip4 grant8 image3 grant9 image4 grant10 image5 grant11 image6 image7 skip5 skip6 skip7 skip8 skip9 skip10 skip11 skip12 skip13 skip14 skip15 skip16 skip17 skip18 skip19 skip20 skip21 skip22 skip23 skip24 skip25 skip26 skip27 skip28 skip29 skip30 skip31 skip32 skip33 skip34 skip35 skip36 skip37 skip38 ev ev2
  let y := roll t (code q ⟨.takeCall h xs,c⟩)
  have test : Located b t (code q ⟨.takeCall h xs,c⟩) ∧
      trace t (code q ⟨.takeCall h xs,c⟩) = traceAt b (ptr s) (frame s) (arg s) (dst s) q ⟨.takeCall h xs,c⟩ ∧
      (∀ o ∈ traceAt b (ptr s) (frame s) (arg s) (dst s) q ⟨.takeCall h xs,c⟩, permits r o) ∧
      y.mem = (write (write (write (write (write (write (write t.mem (ptr s+word (q.events+(c.pos+16))) q.wire) (ptr s+word (q.events+(c.pos+24))) (amount q c h)) (frame s+word 32) h.heap.offset) (frame s+word 40) (amount q c h)) (frame s+word 48) (word q.slot)) (frame s+word 56) 0) (link s) (resume b (.takeCall h xs))) ∧
      kept s y ∧ registers s q y (Edge.dst q ⟨.takeCall h xs,c⟩) ∧
      Args (instanceAt b s q ⟨.takeCall h xs,c⟩ (Job.consume (writing q c h) (take q c h))) y ∧ packed (instanceAt b s q ⟨.takeCall h xs,c⟩ (Job.consume (writing q c h) (take q c h))) (read y.mem) (second (instanceAt b s q ⟨.takeCall h xs,c⟩ (Job.consume (writing q c h) (take q c h)))) := by
    simp [y,code,event,traceAt,trace,Located,roll,Control,registers,kept,QReset.status,QEvent.status,
      word,ptr,dst,arg,buffers,Addresses.stream,Addresses.pos,Addresses.events,location,
      Edge.src,Edge.dst,resume,BitVec.ofNat_add,BitVec.add_assoc,BitVec.sub_eq_add_neg,
      extra,answer,opened,bump,afterWrite,read,write,ret,link,
      effect,effectWith,again,load,store,callEffect,permits,offsets,Cpu.setReg,Regs.set,Regs.get,
      Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,
      OnStreamClose.X86_64.logic_e,OnStreamClose.X86_64.logic_ne,OnStreamClose.X86_64.eqFlag,
      OnStreamClose.X86_64.neFlag,ShellSize.X86_64.trunc_quad,Handle.X86_64.shift,Slot.X86_64.advanced,
      OnStreamClose.X86_64.zero,Cpu.push,Cpu.writeMem,Cpu.getXmm,instructions,sites,HeapFree.word,BitVec.ofNat_toNat,QEvent.Reservation.offset,QRoom.headerBytes,Cursor.pos,opening,closing,writing,reset,Invocation.first,Invocation.third,Addresses.body,instanceAt,context,second,third,target,qroomBase,stream_handleBase,chunk_takeBase,qeventBase,qresetBase,take,belowEq,select,mask80,ne80,Args,packed,removeBase,d3,d4,d5,d24,d32,d80,d16384,trunc80,
      conn,stream,output,state,flags,wire,pc,sp,live,k1,k2,k3,k4,k5,im,jump105,ok1,ok2,status,ext,headAt,headEq,headNe,nonzero,whereAt,shift0,payload,canCall,linkW,grant0,offsetAt,grant1,grant2,grant3,image1,grant4,skip1,grant5,image2,grant6,skip2,grant7,skip3,skip4,grant8,image3,grant9,image4,grant10,image5,grant11,image6,image7,skip5,skip6,skip7,skip8,skip9,skip10,skip11,skip12,skip13,skip14,skip15,skip16,skip17,skip18,skip19,skip20,skip21,skip22,skip23,skip24,skip25,skip26,skip27,skip28,skip29,skip30,skip31,skip32,skip33,skip34,skip35,skip36,skip37,skip38,ev,ev2]
  obtain ⟨loc,tr,perm,mem,ctrl⟩ := test
  have run : Segment r b t (traceAt b (ptr s) (frame s) (arg s) (dst s) q ⟨.takeCall h xs,c⟩) y := by
    rw [← tr]
    exact loc.run e.code (tr.symm ▸ perm)
  obtain ⟨keptY,regsY,argsY,packY⟩ := ctrl
  have stableY : Stable (rest s q) (spills s) y.mem := by rw [mem]; exact stable7
  have agreeY : Agree (scratch s) (beforeCall s q rs ⟨.takeCall h xs,c⟩) y.mem := by
    rw [mem,modelCall s q _ _ (Job.consume (writing q c h) (take q c h)) ok rfl]
    simpa only [edits,setup,writer,Addresses.stream,Addresses.pos,Addresses.events,buffers,word,BitVec.ofNat_add,BitVec.add_assoc] using (((((((agree.word (ptr s+word (q.events+(c.pos+16))) q.wire).word (ptr s+word (q.events+(c.pos+24))) (amount q c h)).localStore (privateOf (stackStore s 32 (by decide))) h.heap.offset).localStore (privateOf (stackStore s 40 (by decide))) (amount q c h)).localStore (privateOf (stackStore s 48 (by decide))) (word q.slot)).localStore (privateOf (stackStore s 56 (by decide))) 0).localStore (privateOf (fun a l => Or.inr (linkNested s a l))) (resume b (.takeCall h xs)))
  obtain ⟨u,child,next⟩ := continueCall e path ok (j:=(Job.consume (writing q c h) (take q c h))) rfl stableY keptY regsY argsY packY agreeY
  exact ⟨u,⟨y,run,child⟩,next⟩

end Libp2p.QuicEmit.X86_64
