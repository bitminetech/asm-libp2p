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
set_option maxHeartbeats 3200000
set_option linter.unusedSimpArgs false
open PeerEvict.X86_64 (Stable readStored)
open StreamQueue.X86_64 (weaken self)

variable {r : Rights} {b : Word} {s t u : Cpu} {q : Request} {initial : Cursor}
  {m n : Mem} {rs : List Record} {z : Spot} {P : Word → Prop}

private theorem advanceBack (back : Cpu → Cpu) (s : Cpu) :
    effectWith back 130 s = back s := rfl

private theorem againAt (s : Cpu) (a : Word) (here : s.rip = a+572#64)
    (legal : canonical (a+263#64) = true) : again s = s.setRip (a+263#64) := by
  unfold again
  rw [here,show a + 572#64 + BitVec.ofNat 64 5 + (-314) = a + 263#64 by bv_omega]
  simp [Cpu.setRipChecked,Cpu.setRip,legal]

@[local simp] private theorem fx127 (back : Cpu → Cpu) (s : Cpu) :
    effectWith back 127 s = load s .rax (s.regs.rsp+40) 5 := rfl
@[local simp] private theorem fx128 (back : Cpu → Cpu) (s : Cpu) :
    effectWith back 128 s = load s .rax (s.regs.rsp+16) 5 := rfl
@[local simp] private theorem fx129 (back : Cpu → Cpu) (s : Cpu) :
    effectWith back 129 s = store (s.setFlags (Flags.add .q (s.mem.readSize .q (s.regs.rbp+360)) s.regs.rax s.flags)) (s.regs.rbp+360) ((s.mem.readSize .q (s.regs.rbp+360)) + s.regs.rax) 7 := rfl
@[local simp] private theorem fx130 (back : Cpu → Cpu) (s : Cpu) :
    effectWith back 130 s = back s := rfl

private theorem later (e : Boundary r b s q initial) (c : Cursor) (h : Chunk) (xs : List Chunk)
    (pc : u.rip = b+572) (live : u.ms = none) (im : ImageLoaded b u.mem)
    (sp : u.regs.rsp = frame s) (k : kept s u)
    (regs : registers s q u (Edge.dst q ⟨.advance h xs,c⟩)) :
    ∃ y, Segment r b u [event b (ptr s) (frame s) (arg s) (dst s) q c 130] y ∧
      y.mem = u.mem ∧ Control b s q (Edge.dst q ⟨.advance h xs,c⟩) y := by
  have canon := e.branches 263 (by decide)
  have loc : Located b u [130] := by simp [Located,pc,live,im,offsets]
  have tr : trace u [130] = [event b (ptr s) (frame s) (arg s) (dst s) q c 130] := by
    simp [trace,event,pc,word,offsets]
  have perm : ∀ o ∈ trace u [130], permits r o := by simp [trace,permits]
  have run := loc.run e.code perm
  rw [tr] at run
  have eq : roll u [130] = u.setRip (b+263#64) := by
    rw [roll,roll,effect,fx130]
    exact againAt u b pc canon
  rw [eq] at run
  exact ⟨_,run,rfl,rfl,sp,live,k,regs,True.intro⟩

theorem step_advance (e : Boundary r b s q initial) (c : Cursor) (h : Chunk) (xs : List Chunk) :
    Progress r b s q initial ⟨.advance h xs,c⟩ := by
  intro rs path ok t inv
  obtain ⟨st,agree,control⟩ := inv
  obtain ⟨pc,sp,live,⟨k1,k2,k3,k4,k5⟩,⟨conn,stream,output,state,flags,wire,ext⟩,ans⟩ := control
  have changeAll := allChanges st
  have im := loaded e changeAll
  have canon := e.branches 263 (by decide)
  have queue : c.queue = h::xs := ok.1
  have testOk : ¬c.room ≤ 40 ∧ (writing q c h).enough := ok.2
  try simp [needsClose,bit] at testOk
  obtain ⟨ok1,ok2⟩ := testOk
  have valid : Ready q c := e.valid _ _ path
  have pending := e.view.pending _ c h xs path
  have oldFlight := readState e agree _ (streamField q 360 (by decide) (by decide))
  simp only [word,BitVec.ofNat_add,←BitVec.add_assoc] at oldFlight
  have flight : read t.mem ((buffers s).stream q+360) = c.flight := oldFlight.trans pending
  have grant0 := (e.stack 40 (by decide)).1
  have grant1 := (e.stack 16 (by decide)).1
  have grant2 := (e.stateRights _ (streamField q 360 (by decide) (by decide)).2).1
  have grant3 := (e.stateRights _ (streamField q 360 (by decide) (by decide)).2).2
  have stable1 : Stable (rest s q) (spills s) (write t.mem (ptr s+word (q.slot+360)) (c.flight+amount q c h)) := st.word (stateWord s q (q.slot+360) (streamField q 360 (by decide) (by decide)))
  have image1 := loaded e (allChanges stable1)
  have skip1 := stackSkip e t.mem (c.flight+amount q c h) 0 (q.slot+360) (by decide) (streamField q 360 (by decide) (by decide))
  have skip2 := stackSkip e t.mem (c.flight+amount q c h) 8 (q.slot+360) (by decide) (streamField q 360 (by decide) (by decide))
  have ev : word q.events + ptr s = ptr s + word q.events := BitVec.add_comm _ _
  have ev2 (d : Word) : word q.events + (ptr s + d) = ptr s + (word q.events + d) := by rw [← BitVec.add_assoc,ev,BitVec.add_assoc]
  simp (config := { implicitDefEqProofs := false }) [word,ptr,dst,arg,buffers,Addresses.stream,Addresses.pos,Addresses.events,location,
      Edge.src,Edge.dst,resume,BitVec.ofNat_add,BitVec.add_assoc,BitVec.sub_eq_add_neg,
      extra,answer,opened,bump,afterWrite,read,write,ret,link,HeapFree.word,BitVec.ofNat_toNat,QEvent.Reservation.offset,QRoom.headerBytes,Cursor.pos,opening,closing,writing,reset,Invocation.first,Invocation.third,Addresses.body,instanceAt,context,second,third,target,qroomBase,stream_handleBase,chunk_takeBase,qeventBase,qresetBase,take] at conn stream output state flags wire pc sp live k1 k2 k3 k4 k5 im canon ok1 ok2 ext flight grant0 grant1 grant2 grant3 image1 skip1 skip2 ev ev2
  let y := roll t [127,128,129]
  have check : ∀ y : Cpu, y = roll t [127,128,129] →
      Located b t [127,128,129] ∧
      trace t [127,128,129] = ([127,128,129].map (event b (ptr s) (frame s) (arg s) (dst s) q c)) ∧
      (∀ o ∈ ([127,128,129].map (event b (ptr s) (frame s) (arg s) (dst s) q c)), permits r o) ∧
      y.mem = (write t.mem (ptr s+word (q.slot+360)) (c.flight+amount q c h)) ∧
      y.rip = b+572 ∧ y.ms = none ∧ ImageLoaded b y.mem ∧ y.regs.rsp = frame s ∧ kept s y ∧ registers s q y (Edge.dst q ⟨.advance h xs,c⟩) := by
    intro y hy
    simp (config := { implicitDefEqProofs := false }) [hy,code,event,traceAt,trace,Located,roll,Control,registers,kept,QReset.status,QEvent.status,
        word,ptr,dst,arg,buffers,Addresses.stream,Addresses.pos,Addresses.events,location,
        Edge.src,Edge.dst,resume,BitVec.ofNat_add,BitVec.add_assoc,BitVec.sub_eq_add_neg,
        extra,answer,opened,bump,afterWrite,read,write,ret,link,
        effect,again,load,store,callEffect,permits,offsets,Cpu.setReg,Regs.set,Regs.get,
        Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,
        OnStreamClose.X86_64.logic_e,OnStreamClose.X86_64.logic_ne,OnStreamClose.X86_64.eqFlag,
        OnStreamClose.X86_64.neFlag,ShellSize.X86_64.trunc_quad,Handle.X86_64.shift,Slot.X86_64.advanced,
        OnStreamClose.X86_64.zero,Cpu.push,Cpu.writeMem,Cpu.getXmm,instructions,sites,HeapFree.word,BitVec.ofNat_toNat,QEvent.Reservation.offset,QRoom.headerBytes,Cursor.pos,opening,closing,writing,reset,Invocation.first,Invocation.third,Addresses.body,instanceAt,context,second,third,target,qroomBase,stream_handleBase,chunk_takeBase,qeventBase,qresetBase,take,belowEq,select,mask80,ne80,Args,packed,removeBase,d3,d4,d5,d24,d32,d80,d16384,trunc80,
        conn,stream,output,state,flags,wire,pc,sp,live,k1,k2,k3,k4,k5,im,canon,ok1,ok2,ext,flight,grant0,grant1,grant2,grant3,image1,skip1,skip2,ev,ev2]
  obtain ⟨loc,tr,perm,mem,ctrl⟩ := check y rfl
  have run : Segment r b t (([127,128,129].map (event b (ptr s) (frame s) (arg s) (dst s) q c))) y := by
    rw [← tr]
    exact loc.run e.code (tr.symm ▸ perm)
  obtain ⟨t2,tail,eq,ctl⟩ := later e c h xs ctrl.1 ctrl.2.1 ctrl.2.2.1 ctrl.2.2.2.1 ctrl.2.2.2.2.1 ctrl.2.2.2.2.2
  refine ⟨t2,⟨t2,run.append tail,rfl⟩,?_,?_,ctl⟩
  · rw [eq,mem]; exact stable1
  · rw [eq,mem,modelMove s q _ _ ok rfl]
    simpa only [edits,setup,writer,Addresses.stream,Addresses.pos,Addresses.events,buffers,word,BitVec.ofNat_add,BitVec.add_assoc] using (agree.word (ptr s+word (q.slot+360)) (c.flight+amount q c h))

end Libp2p.QuicEmit.X86_64
