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

@[local simp] private theorem fx213 (back : Cpu → Cpu) (s : Cpu) :
    effectWith back 213 s = load s .rax (s.regs.rsp) 4 := rfl
@[local simp] private theorem fx214 (back : Cpu → Cpu) (s : Cpu) :
    effectWith back 214 s = ((s.undefBit.2.setFlags (Flags.logic .q (s.regs.rax &&& 80) s.undefBit.1 s.flags)).setReg .q .rax (s.regs.rax &&& 80)).setRip (s.rip+4) := rfl
@[local simp] private theorem fx215 (back : Cpu → Cpu) (s : Cpu) :
    effectWith back 215 s = (s.setFlags (Flags.sub .q s.regs.rax 80 s.flags)).setRip (s.rip+4) := rfl
@[local simp] private theorem fx216 (back : Cpu → Cpu) (s : Cpu) :
    effectWith back 216 s = if Cc.eval .ne s.flags then s.setRipChecked (s.rip+2+8) else s.setRip (s.rip+2) := rfl
@[local simp] private theorem fx217 (back : Cpu → Cpu) (s : Cpu) :
    effectWith back 217 s = store (s.undefBit.2.setFlags (Flags.logic .q ((s.mem.readSize .q (s.regs.rsp)) ||| 256) s.undefBit.1 s.flags)) (s.regs.rsp) ((s.mem.readSize .q (s.regs.rsp)) ||| 256) 8 := rfl

theorem step_both (e : Boundary r b s q initial) (c : Cursor) :
    Progress r b s q initial ⟨.both,c⟩ := by
  intro rs path ok t inv
  obtain ⟨st,agree,control⟩ := inv
  obtain ⟨pc,sp,live,⟨k1,k2,k3,k4,k5⟩,⟨conn,stream,pos,limit,addr,state,flags,wire,start,ext⟩,ans⟩ := control
  have changeAll := allChanges st
  have im := loaded e changeAll
  have canon := e.branches 962 (by decide)
  have testOk : c.flags &&& 80 = 80 := ok
  try simp [needsClose,bit] at testOk
  have valid : Ready q c := e.valid _ _ path
  have stack := e.stack 0 (by decide)

  have before8 := stackOther s t.mem (c.flags ||| 256) 8 0 (by decide) (by decide) (by decide)
  have before24 := stackOther s t.mem (c.flags ||| 256) 24 0 (by decide) (by decide) (by decide)
  have after := readStored t.mem (frame s) (c.flags ||| 256)
  simp [BitVec.lt_def,BitVec.le_def,word,ptr,dst,receipt,arg,buffers,Addresses.stream,Addresses.pos,Addresses.connection,location,
      Edge.src,Edge.dst,resume,BitVec.ofNat_add,BitVec.add_assoc,BitVec.sub_eq_add_neg,
      answer,opened,granted,resetCursor,finCursor,afterWrite,Cursor.pos,Cursor.room,read,write,ret,link] at conn stream pos limit addr state flags wire start pc sp live k1 k2 k3 k4 k5 im canon testOk stack before8 before24 after
  let y := roll t (code q ⟨.both,c⟩)
  have check : ∀ y : Cpu, y = roll t (code q ⟨.both,c⟩) →
      Located b t (code q ⟨.both,c⟩) ∧
      trace t (code q ⟨.both,c⟩) = traceAt b (ptr s) (frame s) (arg s) (dst s) (receipt s) q ⟨.both,c⟩ ∧
      (∀ o ∈ traceAt b (ptr s) (frame s) (arg s) (dst s) (receipt s) q ⟨.both,c⟩, permits r o) ∧
      y.mem = write t.mem (frame s) (c.flags ||| 256) ∧
      Control b s q (Edge.dst q ⟨.both,c⟩) y := by
    intro y hy
    simp (config := { implicitDefEqProofs := false }) [hy,code,event,traceAt,trace,Located,roll,Control,registers,kept,
      BitVec.lt_def,BitVec.le_def,word,ptr,dst,receipt,arg,buffers,Addresses.stream,Addresses.pos,Addresses.connection,location,
      Edge.src,Edge.dst,resume,BitVec.ofNat_add,BitVec.add_assoc,BitVec.sub_eq_add_neg,
      answer,opened,granted,resetCursor,finCursor,afterWrite,Cursor.pos,Cursor.room,read,write,ret,link,
      effect,again,load,store,callEffect,permits,offsets,Cpu.setReg,Regs.set,Regs.get,
      Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,
      OnStreamClose.X86_64.logic_e,OnStreamClose.X86_64.logic_ne,OnStreamClose.X86_64.eqFlag,
      OnStreamClose.X86_64.neFlag,ShellSize.X86_64.trunc_quad,Handle.X86_64.shift,Slot.X86_64.advanced,
      OnStreamClose.X86_64.zero,Cpu.push,Cpu.writeMem,Cpu.getXmm,instructions,sites,mask80,ne80,trunc80,d80,
      conn,stream,pos,limit,addr,state,flags,wire,start,pc,sp,live,k1,k2,k3,k4,k5,im,canon,testOk,stack,before8,before24,after]
  obtain ⟨loc,tr,perm,mem,ctrl⟩ := check y rfl
  have run : Segment r b t (traceAt b (ptr s) (frame s) (arg s) (dst s) (receipt s) q ⟨.both,c⟩) y := by
    rw [← tr]
    exact loc.run e.code (tr.symm ▸ perm)
  refine ⟨y,⟨y,run,rfl⟩,?_,?_,ctrl⟩
  · rw [mem]
    simpa [word] using (st.word (v:=c.flags ||| 256) (stackRest s q 0 (by decide) (by decide)))
  · rw [mem,modelMove s q _ _ ok rfl]
    simpa [word,edits] using agree.localStore (privateOf (stackStore s 0 (by decide))) (c.flags ||| 256)

end Libp2p.YamuxEmit.X86_64
