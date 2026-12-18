import Proofs.OnStreamCloseX86_64Ready
import Proofs.PeerEvictX86_64Setup
import Proofs.MplexEmitX86_64Words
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

@[local simp] private theorem fx20 (back : Val → Cpu → Cpu) (s : Cpu) :
    effectWith back 20 s = (s.undefBit.2.setFlags (Flags.logic .q (s.regs.rax &&& 32) s.undefBit.1 s.flags)).setRip (s.rip+6) := rfl
@[local simp] private theorem fx21 (back : Val → Cpu → Cpu) (s : Cpu) :
    effectWith back 21 s = if Cc.eval .e s.flags then s.setRipChecked (s.rip+2+(43)) else s.setRip (s.rip+2) := rfl
@[local simp] private theorem fx22 (back : Val → Cpu → Cpu) (s : Cpu) :
    effectWith back 22 s = (s.setReg .q .rcx s.regs.r13).setRip (s.rip+3) := rfl
@[local simp] private theorem fx23 (back : Val → Cpu → Cpu) (s : Cpu) :
    effectWith back 23 s = ((s.setFlags (Flags.sub .q s.regs.rcx s.regs.r12 s.flags)).setReg .q .rcx (s.regs.rcx-s.regs.r12)).setRip (s.rip+3) := rfl
@[local simp] private theorem fx24 (back : Val → Cpu → Cpu) (s : Cpu) :
    effectWith back 24 s = (s.setFlags (Flags.sub .q s.regs.rcx 16 s.flags)).setRip (s.rip+4) := rfl
@[local simp] private theorem fx25 (back : Val → Cpu → Cpu) (s : Cpu) :
    effectWith back 25 s = if Cc.eval .b s.flags then s.setRipChecked (s.rip+6+(529)) else s.setRip (s.rip+6) := rfl

private def code (_q : Request) (_e : Edge) : List (Fin 166) := [20, 21, 22, 23, 24, 25]

theorem step_resetFull (e : Boundary r b s q initial) (c : Cursor) :
    Progress r b s q initial ⟨.resetFull,c⟩ := by
  intro rs path ok t inv
  obtain ⟨st,agree,control⟩ := inv
  obtain ⟨pc,sp,live,⟨k1,k2,k3,k4,k5⟩,⟨conn,stream,pos,limit,addr,state,flags,wire,ext⟩,ans⟩ := control
  have changeAll := allChanges st
  have im := loaded e changeAll
  have canon := e.branches 617 (by decide)
  have testOk : bit c.flags 32 ∧ c.room q < 16 := ok
  try simp [needsClose,bit] at testOk
  obtain ⟨ok1,ok2⟩ := testOk
  have valid : Ready q c := e.valid _ _ path
  have difference : dst s+q.skip+q.capacity - (dst s+c.pos q) = c.room q := by unfold Cursor.pos Cursor.room; bv_omega
  simp [BitVec.lt_def,BitVec.le_def,word,ptr,dst,receipt,arg,buffers,Addresses.stream,Addresses.pos,Addresses.connection,location,
      Edge.src,Edge.dst,resume,BitVec.ofNat_add,BitVec.add_assoc,BitVec.sub_eq_add_neg,
      answer,current,opened,resetCursor,finCursor,afterWrite,Cursor.pos,Cursor.room,read,write,ret,link] at conn stream pos limit addr state flags wire pc sp live k1 k2 k3 k4 k5 im canon ok1 ok2 ans difference
  let y := roll t (code q ⟨.resetFull,c⟩)
  have check : ∀ y : Cpu, y = roll t (code q ⟨.resetFull,c⟩) →
      Located b t (code q ⟨.resetFull,c⟩) ∧
      trace t (code q ⟨.resetFull,c⟩) = traceAt b (ptr s) (frame s) (arg s) (dst s) (receipt s) q ⟨.resetFull,c⟩ ∧
      (∀ o ∈ traceAt b (ptr s) (frame s) (arg s) (dst s) (receipt s) q ⟨.resetFull,c⟩, permits r o) ∧
      y.mem = t.mem ∧
      Control b s q (Edge.dst q ⟨.resetFull,c⟩) y := by
    intro y hy
    simp (config := { implicitDefEqProofs := false }) [hy,code,event,block,traceAt,trace,Located,roll,Control,registers,kept,
      BitVec.lt_def,BitVec.le_def,word,ptr,dst,receipt,arg,buffers,Addresses.stream,Addresses.pos,Addresses.connection,location,
      Edge.src,Edge.dst,resume,BitVec.ofNat_add,BitVec.add_assoc,BitVec.sub_eq_add_neg,
      answer,current,opened,resetCursor,finCursor,afterWrite,Cursor.pos,Cursor.room,read,write,ret,link,
      effect,again,load,store,callEffect,permits,offsets,Cpu.setReg,Regs.set,Regs.get,
      Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,
      OnStreamClose.X86_64.logic_e,OnStreamClose.X86_64.logic_ne,OnStreamClose.X86_64.eqFlag,
      OnStreamClose.X86_64.neFlag,ShellSize.X86_64.trunc_quad,Handle.X86_64.shift,Slot.X86_64.advanced,
      OnStreamClose.X86_64.zero,Cpu.push,Cpu.writeMem,Cpu.getXmm,instructions,sites,PeerEvict.X86_64.carry,
      conn,stream,pos,limit,addr,state,flags,wire,pc,sp,live,k1,k2,k3,k4,k5,im,canon,ok1,ok2,ans,difference]
  obtain ⟨loc,tr,perm,mem,ctrl⟩ := check y rfl
  have run : Segment r b t (traceAt b (ptr s) (frame s) (arg s) (dst s) (receipt s) q ⟨.resetFull,c⟩) y := by
    rw [← tr]
    exact loc.run e.code (tr.symm ▸ perm)
  refine ⟨y,⟨y,run,rfl⟩,?_,?_,ctrl⟩
  · rw [mem]; exact st
  · rw [mem,modelMove s q _ _ ok rfl]; exact agree

end Libp2p.MplexEmit.X86_64
