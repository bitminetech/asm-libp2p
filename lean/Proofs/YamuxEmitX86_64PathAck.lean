import Proofs.YamuxEmitX86_64Header
import Proofs.OnStreamCloseX86_64Ready
import Proofs.PeerEvictX86_64Setup
import Proofs.YamuxEmitX86_64Words
namespace Libp2p.YamuxEmit.X86_64
open X86 hiding Region
open VarintPut.X86_64 (Region Observation)
open PeerRelease.X86_64 (Rights)


set_option maxRecDepth 18000
set_option maxHeartbeats 6500000
set_option linter.unusedSimpArgs false
open PeerEvict.X86_64 (Stable readStored)
open StreamQueue.X86_64 (weaken self)

variable {r : Rights} {b : Word} {s t u : Cpu} {q : Request} {initial : Cursor}
  {m n : Mem} {rs : List Record} {z : Spot} {P : Word → Prop}

@[local simp] private theorem fx81 (back : Cpu → Cpu) (s : Cpu) :
    effectWith back 81 s = load s .rax (s.regs.rsp+80) 5 := rfl
@[local simp] private theorem fx82 (back : Cpu → Cpu) (s : Cpu) :
    effectWith back 82 s = load s .r10 (s.regs.rsp+64) 5 := rfl
@[local simp] private theorem fx83 (back : Cpu → Cpu) (s : Cpu) :
    effectWith back 83 s = store s (s.regs.rax) s.regs.r10 3 := rfl
@[local simp] private theorem fx84 (back : Cpu → Cpu) (s : Cpu) :
    effectWith back 84 s = (s.setReg .d .r10 (s.mem.readSize .d (s.regs.rsp+72))).setRip (s.rip+5) := rfl
@[local simp] private theorem fx85 (back : Cpu → Cpu) (s : Cpu) :
    effectWith back 85 s = ({s with mem := s.mem.writeSize .d (s.regs.rax+8) (Value.trunc .d s.regs.r10)} : Cpu).setRip (s.rip+4) := rfl
@[local simp] private theorem fx86 (back : Cpu → Cpu) (s : Cpu) :
    effectWith back 86 s = ((s.setFlags (Flags.add .q s.regs.rax 12 s.flags)).setReg .q .rax (s.regs.rax+12)).setRip (s.rip+4) := rfl
@[local simp] private theorem fx87 (back : Cpu → Cpu) (s : Cpu) :
    effectWith back 87 s = (s.setReg .q .r12 s.regs.rax).setRip (s.rip+3) := rfl
@[local simp] private theorem fx88 (back : Cpu → Cpu) (s : Cpu) :
    effectWith back 88 s = (s.undefBit.2.setFlags (Flags.logic .q ((s.mem.readSize .q (s.regs.rsp)) &&& 4) s.undefBit.1 s.flags)).setRip (s.rip+8) := rfl
@[local simp] private theorem fx89 (back : Cpu → Cpu) (s : Cpu) :
    effectWith back 89 s = if Cc.eval .e s.flags then s.setRipChecked (s.rip+2+7) else s.setRip (s.rip+2) := rfl
@[local simp] private theorem fx90 (back : Cpu → Cpu) (s : Cpu) :
    effectWith back 90 s = store (s.setFlags (Flags.dec .q (s.mem.readSize .q (s.regs.rbx+1536)) s.flags)) (s.regs.rbx+1536) ((s.mem.readSize .q (s.regs.rbx+1536))-1) 7 := rfl
@[local simp] private theorem fx91 (back : Cpu → Cpu) (s : Cpu) :
    effectWith back 91 s = store (s.undefBit.2.setFlags (Flags.logic .q ((s.mem.readSize .q (s.regs.rsp)) &&& (-7)) s.undefBit.1 s.flags)) (s.regs.rsp) ((s.mem.readSize .q (s.regs.rsp)) &&& (-7)) 5 := rfl

theorem step_ack (e : Boundary r b s q initial) (c : Cursor) :
    Progress r b s q initial ⟨.ack,c⟩ := by
  intro rs path ok t inv
  obtain ⟨st,agree,control⟩ := inv
  obtain ⟨pc,sp,live,⟨k1,k2,k3,k4,k5⟩,⟨conn,stream,pos,limit,addr,state,flags,wire,start,ext⟩,ans⟩ := control
  have changeAll := allChanges st
  have im := loaded e changeAll
  have canon := e.branches 398 (by decide)
  have testOk : bit c.flags 4 ∧ ¬c.room q < 12 := ok
  try simp [needsClose,bit] at testOk
  obtain ⟨ok1,ok2⟩ := testOk
  have valid : Ready q c := e.valid _ _ path
  have difference : dst s+q.skip+q.capacity - (dst s+c.pos q) = c.room q := by unfold Cursor.pos Cursor.room; bv_omega
  have stack := e.stack 0 (by decide)
  have space : ¬ c.room q < 12 := ok.2
  have enough := headerFits valid space
  obtain ⟨dest,bytes⟩ := ans
  have published := publishEq e enough (opening q c).header t.mem bytes
  have stable := publishRest enough (opening q c).header st
  have nextImage := loaded e (allChanges stable)
  have low := e.outputWrite (c.pos q).toNat 8 (by omega)
  have high := e.outputWrite ((c.pos q).toNat+8) 4 (by omega)
  have part := firstWrite s enough t.mem (read t.mem ((buffers s).args+32))
  have middle : Stable (rest s q) (spills s) (write t.mem ((buffers s).pos q c) (read t.mem ((buffers s).args+32))) := by
    exact fun x hx => (part _ (fun y => hx (.inr (.inr (.inr (.inr y)))))).trans (st _ hx)
  have midImage := loaded e (allChanges middle)
  have writeLow := low
  have writeHigh := high
  have readTail := e.headerRead
  have read64 := (e.stack 64 (by decide)).1
  have read80 := (e.stack 80 (by decide)).1
  have md : Metadata (read t.mem) (buffers s) q c := fields e path True.intro agree
  have prior0 := priorStack e enough (opening q c).header t.mem 0 (by decide)
  have prior8 := priorStack e enough (opening q c).header t.mem 8 (by decide)
  have prior24 := priorStack e enough (opening q c).header t.mem 24 (by decide)
  have fit1536 := backlogField valid
  have priorState1536 := priorState e enough (opening q c).header t.mem _ fit1536
  have old1536 := md.backlog
  have stateR1536 := (e.stateRights _ fit1536.2).1
  have stateW1536 := (e.stateRights _ fit1536.2).2
  have old1536x0 := stackSkip e (publish s q c (opening q c).header t.mem) (c.backlog-1) 0 _ (by decide) fit1536
  have old1536x8 := stackSkip e (publish s q c (opening q c).header t.mem) (c.backlog-1) 8 _ (by decide) fit1536
  have old1536x24 := stackSkip e (publish s q c (opening q c).header t.mem) (c.backlog-1) 24 _ (by decide) fit1536
  have stable1536 := stable.word (v:=(c.backlog-1)) (stateWord s q _ fit1536)
  have image1536 := loaded e (allChanges stable1536)
  have prev8 := stackOther s (write (publish s q c (opening q c).header t.mem) ((buffers s).connection q+1536) (c.backlog-1)) (c.flags &&& (-7)) 8 0 (by decide) (by decide) (by decide)
  have prev24 := stackOther s (write (publish s q c (opening q c).header t.mem) ((buffers s).connection q+1536) (c.backlog-1)) (c.flags &&& (-7)) 24 0 (by decide) (by decide) (by decide)
  have newValue := readStored (write (publish s q c (opening q c).header t.mem) ((buffers s).connection q+1536) (c.backlog-1)) (frame s) (c.flags &&& (-7))
  simp only [word,BitVec.ofNat_add,BitVec.ofNat_toNat] at writeLow writeHigh
  simp [BitVec.lt_def,BitVec.le_def,word,ptr,dst,receipt,arg,buffers,Addresses.stream,Addresses.pos,Addresses.connection,location,
      Edge.src,Edge.dst,resume,BitVec.ofNat_add,BitVec.add_assoc,BitVec.sub_eq_add_neg,
      answer,opened,granted,resetCursor,finCursor,afterWrite,Cursor.pos,Cursor.room,read,write,ret,link,BitVec.ofNat_toNat] at conn stream pos limit addr state flags wire start pc sp live k1 k2 k3 k4 k5 im canon ok1 ok2 difference stack dest published nextImage midImage writeLow writeHigh readTail read64 read80 prior0 prior8 prior24 priorState1536 old1536 stateR1536 stateW1536 old1536x0 old1536x8 old1536x24 image1536 prev8 prev24 newValue
  let y := roll t (code q ⟨.ack,c⟩)
  have check : ∀ y : Cpu, y = roll t (code q ⟨.ack,c⟩) →
      Located b t (code q ⟨.ack,c⟩) ∧
      trace t (code q ⟨.ack,c⟩) = traceAt b (ptr s) (frame s) (arg s) (dst s) (receipt s) q ⟨.ack,c⟩ ∧
      (∀ o ∈ traceAt b (ptr s) (frame s) (arg s) (dst s) (receipt s) q ⟨.ack,c⟩, permits r o) ∧
      y.mem = (write (write (publish s q c (opening q c).header t.mem) ((buffers s).connection q+1536) (c.backlog-1)) (frame s) (c.flags &&& (-7))) ∧
      Control b s q (Edge.dst q ⟨.ack,c⟩) y := by
    intro y hy
    simp (config := { implicitDefEqProofs := false }) [hy,code,event,traceAt,trace,Located,roll,Control,registers,kept,
      BitVec.lt_def,BitVec.le_def,word,ptr,dst,receipt,arg,buffers,Addresses.stream,Addresses.pos,Addresses.connection,location,
      Edge.src,Edge.dst,resume,BitVec.ofNat_add,BitVec.add_assoc,BitVec.sub_eq_add_neg,
      answer,opened,granted,resetCursor,finCursor,afterWrite,Cursor.pos,Cursor.room,read,write,ret,link,
      effect,again,load,store,callEffect,permits,offsets,Cpu.setReg,Regs.set,Regs.get,
      Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,
      OnStreamClose.X86_64.logic_e,OnStreamClose.X86_64.logic_ne,OnStreamClose.X86_64.eqFlag,
      OnStreamClose.X86_64.neFlag,ShellSize.X86_64.trunc_quad,Handle.X86_64.shift,Slot.X86_64.advanced,
      OnStreamClose.X86_64.zero,Cpu.push,Cpu.writeMem,Cpu.getXmm,instructions,sites,BitVec.ofNat_toNat,mask80,ne80,trunc80,d80,
      conn,stream,pos,limit,addr,state,flags,wire,start,pc,sp,live,k1,k2,k3,k4,k5,im,canon,ok1,ok2,difference,stack,dest,published,nextImage,midImage,writeLow,writeHigh,readTail,read64,read80,prior0,prior8,prior24,priorState1536,old1536,stateR1536,stateW1536,old1536x0,old1536x8,old1536x24,image1536,prev8,prev24,newValue]
  obtain ⟨loc,tr,perm,mem,ctrl⟩ := check y rfl
  have run : Segment r b t (traceAt b (ptr s) (frame s) (arg s) (dst s) (receipt s) q ⟨.ack,c⟩) y := by
    rw [← tr]
    exact loc.run e.code (tr.symm ▸ perm)
  refine ⟨y,⟨y,run,rfl⟩,?_,?_,ctrl⟩
  · rw [mem]
    simpa [word,Addresses.stream,Addresses.connection,buffers,BitVec.ofNat_add,BitVec.add_assoc] using (stable1536.word (v:=(c.flags &&& (-7))) (stackRest s q 0 (by decide) (by decide)))
  · rw [mem,modelMove s q _ _ ok rfl]
    simpa [edits,word] using (((publishAgree (g:=c) s q (opening q c).header agree).word ((buffers s).connection q+1536) (c.backlog-1)).localStore (privateOf (stackStore s 0 (by decide))) (c.flags &&& (-7)))

end Libp2p.YamuxEmit.X86_64
