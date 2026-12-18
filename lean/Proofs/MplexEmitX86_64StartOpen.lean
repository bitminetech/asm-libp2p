import Proofs.OnStreamCloseX86_64Ready
import Proofs.PeerEvictX86_64Setup
import Proofs.MplexEmitX86_64Format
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

@[local simp] private theorem fx31 (back : Val → Cpu → Cpu) (s : Cpu) :
    effectWith back 31 s = (s.undefBit.2.setFlags (Flags.logic .q (s.regs.rax &&& 2) s.undefBit.1 s.flags)).setRip (s.rip+6) := rfl
@[local simp] private theorem fx32 (back : Val → Cpu → Cpu) (s : Cpu) :
    effectWith back 32 s = if Cc.eval .e s.flags then s.setRipChecked (s.rip+2+(69)) else s.setRip (s.rip+2) := rfl
@[local simp] private theorem fx33 (back : Val → Cpu → Cpu) (s : Cpu) :
    effectWith back 33 s = (s.setReg .q .rcx s.regs.r13).setRip (s.rip+3) := rfl
@[local simp] private theorem fx34 (back : Val → Cpu → Cpu) (s : Cpu) :
    effectWith back 34 s = ((s.setFlags (Flags.sub .q s.regs.rcx s.regs.r12 s.flags)).setReg .q .rcx (s.regs.rcx-s.regs.r12)).setRip (s.rip+3) := rfl
@[local simp] private theorem fx35 (back : Val → Cpu → Cpu) (s : Cpu) :
    effectWith back 35 s = (s.setFlags (Flags.sub .q s.regs.rcx 48 s.flags)).setRip (s.rip+4) := rfl
@[local simp] private theorem fx36 (back : Val → Cpu → Cpu) (s : Cpu) :
    effectWith back 36 s = if Cc.eval .b s.flags then s.setRipChecked (s.rip+6+(478)) else s.setRip (s.rip+6) := rfl
@[local simp] private theorem fx37 (back : Val → Cpu → Cpu) (s : Cpu) :
    effectWith back 37 s = store s (s.regs.rsp+16) 0 9 := rfl
@[local simp] private theorem fx38 (back : Val → Cpu → Cpu) (s : Cpu) :
    effectWith back 38 s = load s .rax (s.regs.rsp+8) 5 := rfl
@[local simp] private theorem fx39 (back : Val → Cpu → Cpu) (s : Cpu) :
    effectWith back 39 s = OnStreamClose.X86_64.zero s .r8 3 := rfl
@[local simp] private theorem fx40 (back : Val → Cpu → Cpu) (s : Cpu) :
    effectWith back 40 s = (s.setReg .d .rcx 10).setRip (s.rip+5) := rfl

private def code (_q : Request) (_e : Edge) : List (Fin 166) := [31, 32, 33, 34, 35, 36, 37, 38, 39, 40]

theorem startOpen (e : Boundary r b s q initial) (c : Cursor)
    (ok : (⟨.openCall,c⟩ : Edge).ok q)
    (inv : Inv b s q initial rs ⟨.syn,c⟩ t) :
    ∃ y, Segment r b t (block b (ptr s) (frame s) (arg s) (dst s) (receipt s) q c 0 0 [31, 32, 33, 34, 35, 36, 37, 38, 39, 40]) y ∧
      DigitsInv b s q c (model s q rs ⟨.syn,c⟩) false 0 q.id y := by
  obtain ⟨st,agree,control⟩ := inv
  obtain ⟨pc,sp,live,⟨k1,k2,k3,k4,k5⟩,⟨conn,stream,pos,limit,addr,state,flags,wire,ext⟩,ans⟩ := control
  have changeAll := allChanges st
  have im := loaded e changeAll
  have testOk : bit c.flags 2 ∧ ¬c.room q < 48 := ok
  try simp [needsClose,bit] at testOk
  obtain ⟨ok1,ok2⟩ := testOk
  have difference : dst s+q.skip+q.capacity - (dst s+c.pos q) = c.room q := by unfold Cursor.pos Cursor.room; bv_omega
  have roomNat : ¬(c.room q).toNat < 48 := ok.2
  have grant := e.stack 16 (by decide)
  have local8 := e.stack 8 (by decide)
  have old0 := stackOther s t.mem 0 0 16 (by decide) (by decide) (by decide)
  have old8 := stackOther s t.mem 0 8 16 (by decide) (by decide) (by decide)
  have set16 := stored t.mem (frame s+word 16) 0
  have stable : Stable (rest s q) (spills s) (write t.mem (frame s+word 16) 0) := st.word (stackRest s q 16 (by decide) (by decide))
  have image := loaded e (allChanges stable)
  simp [BitVec.lt_def,BitVec.le_def,word,ptr,dst,receipt,arg,buffers,Addresses.stream,Addresses.pos,Addresses.connection,location,
      Edge.src,Edge.dst,resume,BitVec.ofNat_add,BitVec.add_assoc,BitVec.sub_eq_add_neg,
      answer,current,opened,resetCursor,finCursor,afterWrite,Cursor.pos,Cursor.room,read,write,ret,link] at conn stream pos limit addr state flags wire pc sp live k1 k2 k3 k4 k5 im ok1 ok2 ans difference roomNat grant local8 old0 old8 set16 image
  let y := roll t (code q ⟨.openCall,c⟩)
  have check : ∀ y : Cpu, y = roll t (code q ⟨.openCall,c⟩) →
      Located b t (code q ⟨.openCall,c⟩) ∧
      trace t (code q ⟨.openCall,c⟩) = block b (ptr s) (frame s) (arg s) (dst s) (receipt s) q c 0 0 [31, 32, 33, 34, 35, 36, 37, 38, 39, 40] ∧
      (∀ o ∈ block b (ptr s) (frame s) (arg s) (dst s) (receipt s) q c 0 0 [31, 32, 33, 34, 35, 36, 37, 38, 39, 40], permits r o) ∧
      y.mem = write t.mem (frame s+word 16) 0 ∧
      atDigit b s q c false 0 q.id y ∧ read y.mem (frame s) = c.flags ∧ read y.mem (frame s+8) = q.id ∧ read y.mem (frame s+16) = 0 := by
    intro y hy
    simp (config := { implicitDefEqProofs := false }) [hy,code,event,block,traceAt,trace,Located,roll,Control,registers,kept,
      BitVec.lt_def,BitVec.le_def,word,ptr,dst,receipt,arg,buffers,Addresses.stream,Addresses.pos,Addresses.connection,location,
      Edge.src,Edge.dst,resume,BitVec.ofNat_add,BitVec.add_assoc,BitVec.sub_eq_add_neg,
      answer,current,opened,resetCursor,finCursor,afterWrite,Cursor.pos,Cursor.room,read,write,ret,link,
      effect,again,load,store,callEffect,permits,offsets,Cpu.setReg,Regs.set,Regs.get,
      Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,
      OnStreamClose.X86_64.logic_e,OnStreamClose.X86_64.logic_ne,OnStreamClose.X86_64.eqFlag,
      OnStreamClose.X86_64.neFlag,ShellSize.X86_64.trunc_quad,Handle.X86_64.shift,Slot.X86_64.advanced,
      OnStreamClose.X86_64.zero,Cpu.push,Cpu.writeMem,Cpu.getXmm,instructions,sites,PeerEvict.X86_64.carry,atDigit,Carry,show Value.trunc .d 10#64 = 10#64 from rfl,Nat.not_lt.mpr roomNat,
      conn,stream,pos,limit,addr,state,flags,wire,pc,sp,live,k1,k2,k3,k4,k5,im,ok1,ok2,ans,difference,roomNat,grant,local8,old0,old8,set16,image]
  obtain ⟨loc,tr,perm,mem,ctrl⟩ := check y rfl
  have run : Segment r b t (block b (ptr s) (frame s) (arg s) (dst s) (receipt s) q c 0 0 [31, 32, 33, 34, 35, 36, 37, 38, 39, 40]) y := by
    rw [← tr]
    exact loc.run e.code (tr.symm ▸ perm)
  refine ⟨y,run,?_,?_,ctrl⟩
  · rw [mem]; exact stable
  · rw [mem]; exact agree.localStore (privateOf (stackStore s 16 (by decide))) 0

end Libp2p.MplexEmit.X86_64
