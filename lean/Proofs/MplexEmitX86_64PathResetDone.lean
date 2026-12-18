import Proofs.OnStreamCloseX86_64Ready
import Proofs.PeerEvictX86_64Setup
import Proofs.MplexEmitX86_64Wire
namespace Libp2p.MplexEmit.X86_64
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

@[local simp] private theorem fx115 (back : Val → Cpu → Cpu) (s : Cpu) :
    effectWith back 115 s = load s .rax (s.regs.rsp+16) 5 := rfl
@[local simp] private theorem fx116 (back : Val → Cpu → Cpu) (s : Cpu) :
    effectWith back 116 s = (s.undefBit.2.setFlags (Flags.logic .q s.regs.rax s.undefBit.1 s.flags)).setRip (s.rip+3) := rfl
@[local simp] private theorem fx117 (back : Val → Cpu → Cpu) (s : Cpu) :
    effectWith back 117 s = if Cc.eval .e s.flags then s.setRipChecked (s.rip+2+(22)) else s.setRip (s.rip+2) := rfl
@[local simp] private theorem fx118 (back : Val → Cpu → Cpu) (s : Cpu) :
    effectWith back 118 s = (s.setFlags (Flags.sub .q s.regs.rax 3 s.flags)).setRip (s.rip+4) := rfl
@[local simp] private theorem fx119 (back : Val → Cpu → Cpu) (s : Cpu) :
    effectWith back 119 s = if Cc.eval .b s.flags then s.setRipChecked (s.rip+2+(51)) else s.setRip (s.rip+2) := rfl
@[local simp] private theorem fx120 (back : Val → Cpu → Cpu) (s : Cpu) :
    effectWith back 120 s = (s.setFlags (Flags.sub .q s.regs.rax 5 s.flags)).setRip (s.rip+4) := rfl
@[local simp] private theorem fx121 (back : Val → Cpu → Cpu) (s : Cpu) :
    effectWith back 121 s = if Cc.eval .b s.flags then s.setRipChecked (s.rip+2+(120)) else s.setRip (s.rip+2) := rfl
@[local simp] private theorem fx122 (back : Val → Cpu → Cpu) (s : Cpu) :
    effectWith back 122 s = store (s.undefBit.2.setFlags (Flags.logic .q ((s.mem.readSize .q (s.regs.rsp)) ||| 256) s.undefBit.1 s.flags)) (s.regs.rsp) ((s.mem.readSize .q (s.regs.rsp)) ||| 256) 8 := rfl
@[local simp] private theorem fx123 (back : Val → Cpu → Cpu) (s : Cpu) :
    effectWith back 123 s = s.setRipChecked (s.rip+2+(120)) := rfl

private def code : List (Fin 166) := [115, 116, 117, 118, 119, 120, 121, 122, 123]

private theorem finishWire (e : Boundary r b s q initial) (c : Cursor)
    (st : Stable (rest s q) (spills s) t.mem)
    (ctrl : afterWire s q c (resetHeader c) (b+465) ((buffers s).pos q c + Header.size q (resetHeader c)) t)
    (flags : read t.mem (frame s) = c.flags) (wire : read t.mem (frame s+8) = q.id)
    (kind : read t.mem (frame s+16) = (resetHeader c).kind) (_len : read t.mem (frame s+24) = (resetHeader c).length) :
    ∃ y, Segment r b t (block b (ptr s) (frame s) (arg s) (dst s) (receipt s) q c 0 0 code) y ∧
      y.mem = write t.mem (frame s) (c.flags ||| 256) ∧ Stable (rest s q) (spills s) y.mem ∧
      Control b s q (Edge.dst q ⟨.resetDone,c⟩) y := by
  obtain ⟨pc,⟨sp,live,⟨k1,k2,k3,k4,k5⟩,conn,stream,limit,addr,state⟩,out⟩ := ctrl
  have changeAll := allChanges st
  have im := loaded e changeAll
  have stack16 := e.stack 16 (by decide)
  have canon := e.branches 617 (by decide)
  have stack0 := e.stack 0 (by decide)
  have old := stackOther s t.mem (c.flags ||| 256) 8 0 (by decide) (by decide) (by decide)
  have set0 := stored t.mem (frame s+word 0) (c.flags ||| 256)
  have st' : Stable (rest s q) (spills s) (write t.mem (frame s) (c.flags ||| 256)) := st.word (by simpa [word] using stackRest s q 0 (by decide) (by decide))
  have im' := loaded e (allChanges st')
  simp [BitVec.lt_def,BitVec.le_def,word,ptr,dst,receipt,arg,buffers,Addresses.stream,Addresses.pos,Addresses.connection,location,
      Edge.src,Edge.dst,resume,BitVec.ofNat_add,BitVec.add_assoc,BitVec.sub_eq_add_neg,
      answer,current,opened,resetCursor,finCursor,afterWrite,Cursor.pos,Cursor.room,read,write,ret,link,side,resetHeader,closeHeader,dataHeader,PeerEvict.X86_64.carry] at sp live k1 k2 k3 k4 k5 conn stream limit addr state pc out im stack16 canon flags wire kind _len stack0 old set0 im'
  let y := roll t code
  have check : ∀ y : Cpu, y = roll t code →
      Located b t code ∧ trace t code = block b (ptr s) (frame s) (arg s) (dst s) (receipt s) q c 0 0 code ∧
      (∀ o ∈ block b (ptr s) (frame s) (arg s) (dst s) (receipt s) q c 0 0 code, permits r o) ∧
      y.mem = write t.mem (frame s) (c.flags ||| 256) ∧ Control b s q (Edge.dst q ⟨.resetDone,c⟩) y := by
    intro y hy
    rcases sideCases c.flags with bit0 | bit0 <;>
      simp (config := { implicitDefEqProofs := false }) [hy,event,block,code,trace,Located,roll,Control,registers,kept,
      BitVec.lt_def,BitVec.le_def,word,ptr,dst,receipt,arg,buffers,Addresses.stream,Addresses.pos,Addresses.connection,location,
      Edge.src,Edge.dst,resume,BitVec.ofNat_add,BitVec.add_assoc,BitVec.sub_eq_add_neg,
      answer,current,opened,resetCursor,finCursor,afterWrite,Cursor.pos,Cursor.room,read,write,ret,link,read,write,ret,link,
      effect,again,load,store,callEffect,permits,offsets,Cpu.setReg,Regs.set,Regs.get,
      Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,
      OnStreamClose.X86_64.logic_e,OnStreamClose.X86_64.logic_ne,OnStreamClose.X86_64.eqFlag,
      OnStreamClose.X86_64.neFlag,ShellSize.X86_64.trunc_quad,Handle.X86_64.shift,Slot.X86_64.advanced,
      OnStreamClose.X86_64.zero,Cpu.push,Cpu.writeMem,Cpu.getXmm,instructions,sites,side,resetHeader,closeHeader,dataHeader,PeerEvict.X86_64.carry,bit0,
      sp,live,k1,k2,k3,k4,k5,conn,stream,limit,addr,state,pc,out,im,stack16,canon,flags,wire,kind,_len,stack0,old,set0,im']
  obtain ⟨loc,tr,perm,mem,post⟩ := check y rfl
  refine ⟨y,?_,mem,?_,post⟩
  · rw [← tr]
    exact loc.run e.code (tr.symm ▸ perm)
  · rw [mem]; exact st'

theorem step_resetDone (e : Boundary r b s q initial) (c : Cursor) :
    Progress r b s q initial ⟨.resetDone,c⟩ := by
  intro rs path ok t inv
  obtain ⟨st,agree,pc,sp,live,keep,⟨conn,stream,pos,limit,addr,state,flags,wire,kind,len⟩,ans⟩ := inv
  have valid : Ready q c := e.valid _ _ path
  have room : ¬c.room q < 16 := ok
  have fit : (c.pos q).toNat + (Header.bytes q (resetHeader c)).length ≤ span q := by
    have := fitsSpace valid
    have size := headerBound q (resetHeader c) (by change 0 ≤ 65535; decide)
    have lim : ¬(c.room q).toNat < 16 := room
    omega
  have ctl : beforeWire s q c (resetHeader c) (b+409) t :=
    ⟨pc,⟨sp,live,keep,conn,stream,limit,addr,state⟩,pos⟩
  obtain ⟨keyData,lenData⟩ := ans
  obtain ⟨v,first,vm,sv,ov,ctrl⟩ := runWire e c (resetHeader c) fit st ctl keyData lenData
  have flags' : read v.mem (frame s) = c.flags := by
    simpa [word] using (outStack e ov 0 (by decide)).trans (by simpa [word] using flags)
  have wire' : read v.mem (frame s+8) = q.id := (outStack e ov 8 (by decide)).trans wire
  have kind' : read v.mem (frame s+16) = (resetHeader c).kind := (outStack e ov 16 (by decide)).trans kind
  have len' : read v.mem (frame s+24) = (resetHeader c).length := (outStack e ov 24 (by decide)).trans len
  obtain ⟨y,tail,ym,sy,post⟩ := finishWire e c sv ctrl flags' wire' kind' len'
  refine ⟨y,⟨y,first.append tail,rfl⟩,sy,?_,post⟩
  rw [ym,vm,modelMove s q _ _ ok rfl]
  have same := agree.bytesAt ((buffers s).pos q c) (Header.bytes q (resetHeader c))
  exact same.localStore (privateOf (by simpa [word] using stackStore s 0 (by decide))) (c.flags ||| 256)

end Libp2p.MplexEmit.X86_64
