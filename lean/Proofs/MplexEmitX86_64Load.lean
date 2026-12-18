import Proofs.OnStreamCloseX86_64Ready
import Proofs.PeerEvictX86_64Setup
import Proofs.MplexEmitX86_64Copy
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

def beforeWire (s : Cpu) (q : Request) (c : Cursor) (_h : Header) (loc : Word) (t : Cpu) :=
  t.rip = loc ∧ Carry s q c t ∧
  t.regs.r12 = (buffers s).pos q c

def afterWire (s : Cpu) (q : Request) (c : Cursor) (_h : Header) (loc out : Word) (t : Cpu) :=
  t.rip = loc ∧ Carry s q c t ∧
  t.regs.r12 = out

@[local simp] private theorem fx99 (back : Val → Cpu → Cpu) (s : Cpu) :
    effectWith back 99 s = load s .rcx (s.regs.rsp+80) 5 := rfl
@[local simp] private theorem fx100 (back : Val → Cpu → Cpu) (s : Cpu) :
    effectWith back 100 s = (s.setReg .q .rsi (s.regs.rsp+88)).setRip (s.rip+5) := rfl

theorem loadKey (e : Boundary r b s q initial) (c : Cursor) (h : Header)
    (len0 : Nat) (st : Stable (rest s q) (spills s) t.mem)
    (ctl : beforeWire s q c h (b+409) t)
    (count : read t.mem (frame s+80) = word len0) :
    ∃ u, Segment r b t (block b (ptr s) (frame s) (arg s) (dst s) (receipt s) q c 0 0 [99, 100]) u ∧ u.mem = t.mem ∧
      atKey s q c h (b+419) (frame s+88) ((buffers s).pos q c) len0 u := by
  obtain ⟨pc,⟨sp,live,⟨k1,k2,k3,k4,k5⟩,conn,stream,limit,addr,state⟩,dest⟩ := ctl
  have changeAll := allChanges st
  have im := loaded e changeAll
  have grant := (e.stack 80 (by decide)).1
  simp [BitVec.lt_def,BitVec.le_def,word,ptr,dst,receipt,arg,buffers,Addresses.stream,Addresses.pos,Addresses.connection,location,
      Edge.src,Edge.dst,resume,BitVec.ofNat_add,BitVec.add_assoc,BitVec.sub_eq_add_neg,
      answer,current,opened,resetCursor,finCursor,afterWrite,Cursor.pos,Cursor.room,read,write,ret,link] at sp live k1 k2 k3 k4 k5 conn stream limit addr state pc im count dest grant
  let y := roll t [99, 100]
  have check : ∀ y : Cpu, y = roll t [99, 100] →
      Located b t [99, 100] ∧ trace t [99, 100] = block b (ptr s) (frame s) (arg s) (dst s) (receipt s) q c 0 0 [99, 100] ∧
      (∀ o ∈ block b (ptr s) (frame s) (arg s) (dst s) (receipt s) q c 0 0 [99, 100], permits r o) ∧
      y.mem = t.mem ∧ atKey s q c h (b+419) (frame s+88) ((buffers s).pos q c) len0 y := by
    intro y hy
    simp (config := { implicitDefEqProofs := false }) [hy,event,block,trace,Located,roll,atKey,Carry,kept,
      BitVec.lt_def,BitVec.le_def,word,ptr,dst,receipt,arg,buffers,Addresses.stream,Addresses.pos,Addresses.connection,location,
      Edge.src,Edge.dst,resume,BitVec.ofNat_add,BitVec.add_assoc,BitVec.sub_eq_add_neg,
      answer,current,opened,resetCursor,finCursor,afterWrite,Cursor.pos,Cursor.room,read,write,ret,link,read,write,ret,link,
      effect,again,load,store,callEffect,permits,offsets,Cpu.setReg,Regs.set,Regs.get,
      Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,
      OnStreamClose.X86_64.logic_e,OnStreamClose.X86_64.logic_ne,OnStreamClose.X86_64.eqFlag,
      OnStreamClose.X86_64.neFlag,ShellSize.X86_64.trunc_quad,Handle.X86_64.shift,Slot.X86_64.advanced,
      OnStreamClose.X86_64.zero,Cpu.push,Cpu.writeMem,Cpu.getXmm,instructions,sites,
      sp,live,k1,k2,k3,k4,k5,conn,stream,limit,addr,state,pc,im,count,dest,grant]
  obtain ⟨loc,tr,perm,mem,ctrl⟩ := check y rfl
  refine ⟨y,?_,mem,ctrl⟩
  rw [← tr]
  exact loc.run e.code (tr.symm ▸ perm)

@[local simp] private theorem fx107 (back : Val → Cpu → Cpu) (s : Cpu) :
    effectWith back 107 s = load s .rcx (s.regs.rsp+104) 5 := rfl
@[local simp] private theorem fx108 (back : Val → Cpu → Cpu) (s : Cpu) :
    effectWith back 108 s = (s.setReg .q .rsi (s.regs.rsp+112)).setRip (s.rip+5) := rfl

theorem loadLen (e : Boundary r b s q initial) (c : Cursor) (h : Header)
    (out : Word) (len0 : Nat) (st : Stable (rest s q) (spills s) t.mem)
    (ctl : afterWire s q c h (b+437) out t)
    (count : read t.mem (frame s+104) = word len0) :
    ∃ u, Segment r b t (block b (ptr s) (frame s) (arg s) (dst s) (receipt s) q c 0 0 [107, 108]) u ∧ u.mem = t.mem ∧
      atLen s q c h (b+447) (frame s+112) out len0 u := by
  obtain ⟨pc,⟨sp,live,⟨k1,k2,k3,k4,k5⟩,conn,stream,limit,addr,state⟩,dest⟩ := ctl
  have changeAll := allChanges st
  have im := loaded e changeAll
  have grant := (e.stack 104 (by decide)).1
  simp [BitVec.lt_def,BitVec.le_def,word,ptr,dst,receipt,arg,buffers,Addresses.stream,Addresses.pos,Addresses.connection,location,
      Edge.src,Edge.dst,resume,BitVec.ofNat_add,BitVec.add_assoc,BitVec.sub_eq_add_neg,
      answer,current,opened,resetCursor,finCursor,afterWrite,Cursor.pos,Cursor.room,read,write,ret,link] at sp live k1 k2 k3 k4 k5 conn stream limit addr state pc im count dest grant
  let y := roll t [107, 108]
  have check : ∀ y : Cpu, y = roll t [107, 108] →
      Located b t [107, 108] ∧ trace t [107, 108] = block b (ptr s) (frame s) (arg s) (dst s) (receipt s) q c 0 0 [107, 108] ∧
      (∀ o ∈ block b (ptr s) (frame s) (arg s) (dst s) (receipt s) q c 0 0 [107, 108], permits r o) ∧
      y.mem = t.mem ∧ atLen s q c h (b+447) (frame s+112) out len0 y := by
    intro y hy
    simp (config := { implicitDefEqProofs := false }) [hy,event,block,trace,Located,roll,atLen,Carry,kept,
      BitVec.lt_def,BitVec.le_def,word,ptr,dst,receipt,arg,buffers,Addresses.stream,Addresses.pos,Addresses.connection,location,
      Edge.src,Edge.dst,resume,BitVec.ofNat_add,BitVec.add_assoc,BitVec.sub_eq_add_neg,
      answer,current,opened,resetCursor,finCursor,afterWrite,Cursor.pos,Cursor.room,read,write,ret,link,read,write,ret,link,
      effect,again,load,store,callEffect,permits,offsets,Cpu.setReg,Regs.set,Regs.get,
      Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,
      OnStreamClose.X86_64.logic_e,OnStreamClose.X86_64.logic_ne,OnStreamClose.X86_64.eqFlag,
      OnStreamClose.X86_64.neFlag,ShellSize.X86_64.trunc_quad,Handle.X86_64.shift,Slot.X86_64.advanced,
      OnStreamClose.X86_64.zero,Cpu.push,Cpu.writeMem,Cpu.getXmm,instructions,sites,
      sp,live,k1,k2,k3,k4,k5,conn,stream,limit,addr,state,pc,im,count,dest,grant]
  obtain ⟨loc,tr,perm,mem,ctrl⟩ := check y rfl
  refine ⟨y,?_,mem,ctrl⟩
  rw [← tr]
  exact loc.run e.code (tr.symm ▸ perm)


end Libp2p.MplexEmit.X86_64
