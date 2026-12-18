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

@[local simp] private theorem fx114 (back : Cpu → Cpu) (s : Cpu) :
    effectWith back 114 s = load s .rax (s.regs.rsp+80) 5 := rfl
@[local simp] private theorem fx115 (back : Cpu → Cpu) (s : Cpu) :
    effectWith back 115 s = load s .r10 (s.regs.rsp+64) 5 := rfl
@[local simp] private theorem fx116 (back : Cpu → Cpu) (s : Cpu) :
    effectWith back 116 s = store s (s.regs.rax) s.regs.r10 3 := rfl
@[local simp] private theorem fx117 (back : Cpu → Cpu) (s : Cpu) :
    effectWith back 117 s = (s.setReg .d .r10 (s.mem.readSize .d (s.regs.rsp+72))).setRip (s.rip+5) := rfl
@[local simp] private theorem fx118 (back : Cpu → Cpu) (s : Cpu) :
    effectWith back 118 s = ({s with mem := s.mem.writeSize .d (s.regs.rax+8) (Value.trunc .d s.regs.r10)} : Cpu).setRip (s.rip+4) := rfl
@[local simp] private theorem fx119 (back : Cpu → Cpu) (s : Cpu) :
    effectWith back 119 s = ((s.setFlags (Flags.add .q s.regs.rax 12 s.flags)).setReg .q .rax (s.regs.rax+12)).setRip (s.rip+4) := rfl
@[local simp] private theorem fx120 (back : Cpu → Cpu) (s : Cpu) :
    effectWith back 120 s = (s.setReg .q .r12 s.regs.rax).setRip (s.rip+3) := rfl
@[local simp] private theorem fx121 (back : Cpu → Cpu) (s : Cpu) :
    effectWith back 121 s = load s .rax (s.regs.rbp+80) 4 := rfl
@[local simp] private theorem fx122 (back : Cpu → Cpu) (s : Cpu) :
    effectWith back 122 s = store (s.setFlags (Flags.add .q (s.mem.readSize .q (s.regs.rbp+72)) s.regs.rax s.flags)) (s.regs.rbp+72) ((s.mem.readSize .q (s.regs.rbp+72)) + s.regs.rax) 4 := rfl
@[local simp] private theorem fx123 (back : Cpu → Cpu) (s : Cpu) :
    effectWith back 123 s = store s (s.regs.rbp+80) 0 8 := rfl

theorem step_updateDone (e : Boundary r b s q initial) (c : Cursor) :
    Progress r b s q initial ⟨.updateDone,c⟩ := by
  intro rs path ok t inv
  obtain ⟨st,agree,control⟩ := inv
  obtain ⟨pc,sp,live,⟨k1,k2,k3,k4,k5⟩,⟨conn,stream,pos,limit,addr,state,flags,wire,start,ext⟩,ans⟩ := control
  have changeAll := allChanges st
  have im := loaded e changeAll
  have canon := e.branches 546 (by decide)
  have testOk : ¬c.room q < 12 := ok
  try simp [needsClose,bit] at testOk
  have valid : Ready q c := e.valid _ _ path
  have difference : dst s+q.skip+q.capacity - (dst s+c.pos q) = c.room q := by unfold Cursor.pos Cursor.room; bv_omega
  have space : ¬ c.room q < 12 := ok
  have enough := headerFits valid space
  obtain ⟨dest,bytes⟩ := ans
  have published := publishEq e enough (YamuxEmit.grant q c).header t.mem bytes
  have stable := publishRest enough (YamuxEmit.grant q c).header st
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
  have prior0 := priorStack e enough (YamuxEmit.grant q c).header t.mem 0 (by decide)
  have prior8 := priorStack e enough (YamuxEmit.grant q c).header t.mem 8 (by decide)
  have prior24 := priorStack e enough (YamuxEmit.grant q c).header t.mem 24 (by decide)
  have fit72 := streamField valid 72 (by decide) (by decide)
  have priorState72 := priorState e enough (YamuxEmit.grant q c).header t.mem _ fit72
  have old72 := md.receive
  have stateR72 := (e.stateRights _ fit72.2).1
  have stateW72 := (e.stateRights _ fit72.2).2
  have old72x0 := stackSkip e (publish s q c (YamuxEmit.grant q c).header t.mem) (c.receive+c.pending) 0 _ (by decide) fit72
  have old72x8 := stackSkip e (publish s q c (YamuxEmit.grant q c).header t.mem) (c.receive+c.pending) 8 _ (by decide) fit72
  have old72x24 := stackSkip e (publish s q c (YamuxEmit.grant q c).header t.mem) (c.receive+c.pending) 24 _ (by decide) fit72
  have stable72 := stable.word (v:=(c.receive+c.pending)) (stateWord s q _ fit72)
  have image72 := loaded e (allChanges stable72)
  have fit80 := streamField valid 80 (by decide) (by decide)
  have priorState80 := priorState e enough (YamuxEmit.grant q c).header t.mem _ fit80
  have old80 := md.pending
  have stateR80 := (e.stateRights _ fit80.2).1
  have stateW80 := (e.stateRights _ fit80.2).2
  have old80x0 := stackSkip e (write (publish s q c (YamuxEmit.grant q c).header t.mem) ((buffers s).stream q+72) (c.receive+c.pending)) 0 0 _ (by decide) fit80
  have old80x8 := stackSkip e (write (publish s q c (YamuxEmit.grant q c).header t.mem) ((buffers s).stream q+72) (c.receive+c.pending)) 0 8 _ (by decide) fit80
  have old80x24 := stackSkip e (write (publish s q c (YamuxEmit.grant q c).header t.mem) ((buffers s).stream q+72) (c.receive+c.pending)) 0 24 _ (by decide) fit80
  have stable80 := stable72.word (v:=0) (stateWord s q _ fit80)
  simp only [word,BitVec.ofNat_add,BitVec.ofNat_toNat] at writeLow writeHigh
  simp [BitVec.lt_def,BitVec.le_def,word,ptr,dst,receipt,arg,buffers,Addresses.stream,Addresses.pos,Addresses.connection,location,
      Edge.src,Edge.dst,resume,BitVec.ofNat_add,BitVec.add_assoc,BitVec.sub_eq_add_neg,
      answer,opened,granted,resetCursor,finCursor,afterWrite,Cursor.pos,Cursor.room,read,write,ret,link,BitVec.ofNat_toNat] at conn stream pos limit addr state flags wire start pc sp live k1 k2 k3 k4 k5 im canon testOk difference dest published nextImage midImage writeLow writeHigh readTail read64 read80 prior0 prior8 prior24 priorState72 old72 stateR72 stateW72 old72x0 old72x8 old72x24 image72 priorState80 old80 stateR80 stateW80 old80x0 old80x8 old80x24
  let y := roll t (code q ⟨.updateDone,c⟩)
  have check : ∀ y : Cpu, y = roll t (code q ⟨.updateDone,c⟩) →
      Located b t (code q ⟨.updateDone,c⟩) ∧
      trace t (code q ⟨.updateDone,c⟩) = traceAt b (ptr s) (frame s) (arg s) (dst s) (receipt s) q ⟨.updateDone,c⟩ ∧
      (∀ o ∈ traceAt b (ptr s) (frame s) (arg s) (dst s) (receipt s) q ⟨.updateDone,c⟩, permits r o) ∧
      y.mem = (write (write (publish s q c (YamuxEmit.grant q c).header t.mem) ((buffers s).stream q+72) (c.receive+c.pending)) ((buffers s).stream q+80) 0) ∧
      Control b s q (Edge.dst q ⟨.updateDone,c⟩) y := by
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
      conn,stream,pos,limit,addr,state,flags,wire,start,pc,sp,live,k1,k2,k3,k4,k5,im,canon,testOk,difference,dest,published,nextImage,midImage,writeLow,writeHigh,readTail,read64,read80,prior0,prior8,prior24,priorState72,old72,stateR72,stateW72,old72x0,old72x8,old72x24,image72,priorState80,old80,stateR80,stateW80,old80x0,old80x8,old80x24]
  obtain ⟨loc,tr,perm,mem,ctrl⟩ := check y rfl
  have run : Segment r b t (traceAt b (ptr s) (frame s) (arg s) (dst s) (receipt s) q ⟨.updateDone,c⟩) y := by
    rw [← tr]
    exact loc.run e.code (tr.symm ▸ perm)
  refine ⟨y,⟨y,run,rfl⟩,?_,?_,ctrl⟩
  · rw [mem]
    simpa [word,Addresses.stream,Addresses.connection,buffers,BitVec.ofNat_add,BitVec.add_assoc] using stable80
  · rw [mem,modelMove s q _ _ ok rfl]
    simpa [edits,word] using (((publishAgree (g:=c) s q (YamuxEmit.grant q c).header agree).word ((buffers s).stream q+72) (c.receive+c.pending)).word ((buffers s).stream q+80) 0)

end Libp2p.YamuxEmit.X86_64
