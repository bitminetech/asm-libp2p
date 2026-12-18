import Proofs.OnStreamCloseX86_64Ready
import Proofs.PeerEvictX86_64Setup
import Proofs.MplexEmitX86_64Send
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
@[local simp] private theorem fx124 (back : Val → Cpu → Cpu) (s : Cpu) :
    effectWith back 124 s = load s .rcx (s.regs.rsp+24) 5 := rfl
@[local simp] private theorem fx131 (back : Val → Cpu → Cpu) (s : Cpu) :
    effectWith back 131 s = store (s.undefBit.2.setFlags (Flags.logic .q ((s.mem.readSize .q (s.regs.rsp)) &&& (-3)) s.undefBit.1 s.flags)) (s.regs.rsp) ((s.mem.readSize .q (s.regs.rsp)) &&& (-3)) 5 := rfl
@[local simp] private theorem fx132 (back : Val → Cpu → Cpu) (s : Cpu) :
    effectWith back 132 s = back (-340) s := rfl

private theorem beginName (e : Boundary r b s q initial) (c : Cursor)
    (st : Stable (rest s q) (spills s) t.mem)
    (ctrl : afterWire s q c (openHeader q) (b+465) ((buffers s).pos q c + Header.size q (openHeader q)) t)
    (kind : read t.mem (frame s+16) = (openHeader q).kind) (len : read t.mem (frame s+24) = (openHeader q).length) :
    ∃ y, Segment r b t (block b (ptr s) (frame s) (arg s) (dst s) (receipt s) q c 0 0 [115, 116, 117, 124]) y ∧
      y.mem = t.mem ∧ Stable (rest s q) (spills s) y.mem ∧
      atName s q c (openHeader q) (b+502) (frame s+32+word (name q).length-1) ((buffers s).pos q c + Header.size q (openHeader q)) (name q).length y := by
  obtain ⟨pc,⟨sp,live,⟨k1,k2,k3,k4,k5⟩,conn,stream,limit,addr,state⟩,out⟩ := ctrl
  have changeAll := allChanges st
  have im := loaded e changeAll
  have canon := e.branches 497 (by decide)
  have grant := e.stack 16 (by decide)
  have grant2 := e.stack 24 (by decide)
  simp [BitVec.lt_def,BitVec.le_def,word,ptr,dst,receipt,arg,buffers,Addresses.stream,Addresses.pos,Addresses.connection,location,
      Edge.src,Edge.dst,resume,BitVec.ofNat_add,BitVec.add_assoc,BitVec.sub_eq_add_neg,
      answer,current,opened,resetCursor,finCursor,afterWrite,Cursor.pos,Cursor.room,read,write,ret,link,openHeader] at sp live k1 k2 k3 k4 k5 conn stream limit addr state pc im out canon grant grant2 kind len
  let y := roll t [115, 116, 117, 124]
  have check : ∀ y : Cpu, y = roll t [115, 116, 117, 124] →
      Located b t [115, 116, 117, 124] ∧ trace t [115, 116, 117, 124] = block b (ptr s) (frame s) (arg s) (dst s) (receipt s) q c 0 0 [115, 116, 117, 124] ∧
      (∀ o ∈ block b (ptr s) (frame s) (arg s) (dst s) (receipt s) q c 0 0 [115, 116, 117, 124], permits r o) ∧
      y.mem = t.mem ∧ atName s q c (openHeader q) (b+502) (frame s+32+word (name q).length-1) ((buffers s).pos q c + Header.size q (openHeader q)) (name q).length y := by
    intro y hy
    simp (config := { implicitDefEqProofs := false }) [hy,event,block,trace,Located,roll,Control,registers,kept,atName,Carry,
      BitVec.lt_def,BitVec.le_def,word,ptr,dst,receipt,arg,buffers,Addresses.stream,Addresses.pos,Addresses.connection,location,
      Edge.src,Edge.dst,resume,BitVec.ofNat_add,BitVec.add_assoc,BitVec.sub_eq_add_neg,
      answer,current,opened,resetCursor,finCursor,afterWrite,Cursor.pos,Cursor.room,read,write,ret,link,read,write,ret,link,
      effect,again,load,store,callEffect,permits,offsets,Cpu.setReg,Regs.set,Regs.get,
      Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,
      OnStreamClose.X86_64.logic_e,OnStreamClose.X86_64.logic_ne,OnStreamClose.X86_64.eqFlag,
      OnStreamClose.X86_64.neFlag,ShellSize.X86_64.trunc_quad,Handle.X86_64.shift,Slot.X86_64.advanced,
      OnStreamClose.X86_64.zero,Cpu.push,Cpu.writeMem,Cpu.getXmm,instructions,sites,openHeader,
      sp,live,k1,k2,k3,k4,k5,conn,stream,limit,addr,state,pc,im,out,canon,grant,grant2,kind,len]
  obtain ⟨loc,tr,perm,mem,post⟩ := check y rfl
  refine ⟨y,?_,mem,?_,post⟩
  · rw [← tr]
    exact loc.run e.code (tr.symm ▸ perm)
  · rw [mem]; exact st

private theorem roll_append_last (v : Cpu) (xs : List (Fin 166)) (j : Fin 166) :
    roll v (xs ++ [j]) = effect j (roll v xs) := by
  induction xs generalizing v with
  | nil => rfl
  | cons i xs ih => exact ih (effect i v)

private theorem loopBack (w : Cpu) (h : w.rip = b+527) (ok : canonical (b+192) = true) :
    effect 132 w = w.setRip (b+192) := by
  rw [effect,fx132,again,h]
  rw [show b+527+BitVec.ofNat 64 5+(-340) = b+192 by bv_omega]
  simp only [Cpu.setRipChecked,ok,if_true,Cpu.setRip]

private def code : List (Fin 166) := [131, 132]

private theorem endName (e : Boundary r b s q initial) (c : Cursor)
    (st : Stable (rest s q) (spills s) t.mem)
    (ctrl : atName s q c (openHeader q) (b+522) (frame s+32+word (name q).length-1-word (name q).length) ((buffers s).pos q c + Header.size q (openHeader q)+word (name q).length) 0 t)
    (flags : read t.mem (frame s) = c.flags) (wire : read t.mem (frame s+8) = q.id) :
    ∃ y, Segment r b t (block b (ptr s) (frame s) (arg s) (dst s) (receipt s) q c 0 0 [131, 132]) y ∧
      y.mem = write t.mem (frame s) (c.flags &&& (-3)) ∧ Stable (rest s q) (spills s) y.mem ∧
      Control b s q (Edge.dst q ⟨.openDone,c⟩) y := by
  obtain ⟨pc,⟨sp,live,⟨k1,k2,k3,k4,k5⟩,conn,stream,limit,addr,state⟩,out,left⟩ := ctrl
  have changeAll := allChanges st
  have im := loaded e changeAll
  have canon := e.branches 192 (by decide)
  have stack0 := e.stack 0 (by decide)
  have old := stackOther s t.mem (c.flags &&& (-3)) 8 0 (by decide) (by decide) (by decide)
  have set0 := stored t.mem (frame s+word 0) (c.flags &&& (-3))
  have st' : Stable (rest s q) (spills s) (write t.mem (frame s) (c.flags &&& (-3))) := st.word (by simpa [word] using stackRest s q 0 (by decide) (by decide))
  have im' := loaded e (allChanges st')
  simp [BitVec.lt_def,BitVec.le_def,word,ptr,dst,receipt,arg,buffers,Addresses.stream,Addresses.pos,Addresses.connection,location,
      Edge.src,Edge.dst,resume,BitVec.ofNat_add,BitVec.add_assoc,BitVec.sub_eq_add_neg,
      answer,current,opened,resetCursor,finCursor,afterWrite,Cursor.pos,Cursor.room,read,write,ret,link,openHeader] at sp live k1 k2 k3 k4 k5 conn stream limit addr state pc im out left flags wire canon stack0 old set0 im'
  let y := roll t code
  have check : ∀ y : Cpu, y = roll t code →
      Located b t code ∧ trace t code = block b (ptr s) (frame s) (arg s) (dst s) (receipt s) q c 0 0 [131, 132] ∧
      (∀ o ∈ block b (ptr s) (frame s) (arg s) (dst s) (receipt s) q c 0 0 [131, 132], permits r o) ∧
      y.mem = write t.mem (frame s) (c.flags &&& (-3)) ∧ Control b s q (Edge.dst q ⟨.openDone,c⟩) y := by
    intro y hy
    let w := roll t ([131] : List (Fin 166))
    have wpc : w.rip = b+527 := by as_aux_lemma =>
      simp [w,roll,effect,store,Cpu.undefBit,Cpu.setFlags,Cpu.setRip,pc,BitVec.add_assoc]
    have last : y = w.setRip (b+192) := by as_aux_lemma =>
      rw [hy,code]
      rw [show ([131, 132] : List (Fin 166)) = [131] ++ [132] by rfl,roll_append_last]
      exact loopBack w wpc canon
    simp (config := { implicitDefEqProofs := false }) [last,w,event,block,code,trace,Located,roll,Control,registers,kept,atName,Carry,
      BitVec.lt_def,BitVec.le_def,word,ptr,dst,receipt,arg,buffers,Addresses.stream,Addresses.pos,Addresses.connection,location,
      Edge.src,Edge.dst,resume,BitVec.ofNat_add,BitVec.add_assoc,BitVec.sub_eq_add_neg,
      answer,current,opened,resetCursor,finCursor,afterWrite,Cursor.pos,Cursor.room,read,write,ret,link,read,write,ret,link,
      effect,again,load,store,callEffect,permits,offsets,Cpu.setReg,Regs.set,Regs.get,
      Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,
      OnStreamClose.X86_64.logic_e,OnStreamClose.X86_64.logic_ne,OnStreamClose.X86_64.eqFlag,
      OnStreamClose.X86_64.neFlag,ShellSize.X86_64.trunc_quad,Handle.X86_64.shift,Slot.X86_64.advanced,
      OnStreamClose.X86_64.zero,Cpu.push,Cpu.writeMem,Cpu.getXmm,instructions,sites,openHeader,
      sp,live,k1,k2,k3,k4,k5,conn,stream,limit,addr,state,pc,im,out,left,flags,wire,canon,stack0,old,set0,im']
  obtain ⟨loc,tr,perm,mem,post⟩ := check y rfl
  refine ⟨y,?_,mem,?_,post⟩
  · rw [← tr]
    exact loc.run e.code (tr.symm ▸ perm)
  · rw [mem]; exact st'

theorem step_openDone (e : Boundary r b s q initial) (c : Cursor) :
    Progress r b s q initial ⟨.openDone,c⟩ := by
  intro rs path ok t inv
  obtain ⟨st,agree,pc,sp,live,keep,⟨conn,stream,pos,limit,addr,state,flags,wire,kind,len⟩,ans⟩ := inv
  have valid : Ready q c := e.valid _ _ path
  have room : ¬c.room q < 48 := ok
  have fit : (c.pos q).toNat + (Header.bytes q (openHeader q)).length ≤ span q := by
    have := fitsSpace valid
    have size := headerBound q (openHeader q) (Nat.le_trans (Nat.le_trans (Nat.mod_le _ _) (nameBound q)) (by decide))
    have lim : ¬(c.room q).toNat < 48 := room
    omega
  have ctl : beforeWire s q c (openHeader q) (b+409) t :=
    ⟨pc,⟨sp,live,keep,conn,stream,limit,addr,state⟩,pos⟩
  obtain ⟨⟨keyData,lenData⟩ ,names⟩ := ans
  obtain ⟨v,first,vm,sv,ov,ctrl⟩ := runWire e c (openHeader q) fit st ctl keyData lenData
  have kind' : read v.mem (frame s+16) = (openHeader q).kind := (outStack e ov 16 (by decide)).trans kind
  have len' : read v.mem (frame s+24) = (openHeader q).length := (outStack e ov 24 (by decide)).trans len
  have space : (c.pos q).toNat+48 ≤ span q := by
    have := fitsSpace valid
    have lim : ¬(c.room q).toNat < 48 := room
    omega
  obtain ⟨w,a1,wm,sw,here⟩ := beginName e c sv ctrl kind' len'
  have ow : Stable (targetBytes s q) t.mem w.mem := by rw [wm]; exact ov
  obtain ⟨u,a2,um,su,ou,last⟩ := sendName e c space sw ow names here
  have flagsU : read u.mem (frame s) = c.flags := by
    simpa [word] using (outStack e ou 0 (by decide)).trans (by simpa [word] using flags)
  have wireU : read u.mem (frame s+8) = q.id := (outStack e ou 8 (by decide)).trans wire
  obtain ⟨y,a3,ym,sy,post⟩ := endName e c su last flagsU wireU
  refine ⟨y,⟨y,((first.append a1).append a2).append a3,rfl⟩,sy,?_,post⟩
  rw [ym,um,wm,vm,modelMove s q _ _ ok rfl]
  have same := (agree.bytesAt ((buffers s).pos q c) (Header.bytes q (openHeader q))).bytesAt
    ((buffers s).pos q c + Header.size q (openHeader q)) (name q)
  exact same.localStore (privateOf (by simpa [word] using stackStore s 0 (by decide))) (c.flags &&& (-3))

end Libp2p.MplexEmit.X86_64
