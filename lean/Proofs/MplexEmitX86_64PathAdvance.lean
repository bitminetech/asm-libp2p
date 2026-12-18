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

@[local simp] private theorem fx148 (back : Val → Cpu → Cpu) (s : Cpu) :
    effectWith back 148 s = load s .rax (s.regs.rsp+72) 5 := rfl
@[local simp] private theorem fx149 (back : Val → Cpu → Cpu) (s : Cpu) :
    effectWith back 149 s = ((s.setFlags (Flags.add .q s.regs.r12 s.regs.rax s.flags)).setReg .q .r12 (s.regs.r12+s.regs.rax)).setRip (s.rip+3) := rfl
@[local simp] private theorem fx150 (back : Val → Cpu → Cpu) (s : Cpu) :
    effectWith back 150 s = back (-415) s := rfl

private theorem roll_append_last (v : Cpu) (xs : List (Fin 166)) (j : Fin 166) :
    roll v (xs ++ [j]) = effect j (roll v xs) := by
  induction xs generalizing v with
  | nil => rfl
  | cons i xs ih => exact ih (effect i v)

private theorem loopBack (w : Cpu) (h : w.rip = b+602) (ok : canonical (b+192) = true) :
    effect 150 w = w.setRip (b+192) := by
  rw [effect,fx150,again,h]
  rw [show b+602+BitVec.ofNat 64 5+(-415) = b+192 by bv_omega]
  simp only [Cpu.setRipChecked,ok,if_true,Cpu.setRip]

private def code (_q : Request) (_e : Edge) : List (Fin 166) := [148, 149, 150]

theorem step_advance (e : Boundary r b s q initial) (c : Cursor) (h : Chunk) (xs : List Chunk) :
    Progress r b s q initial ⟨.advance h xs,c⟩ := by
  intro rs path ok t inv
  obtain ⟨st,agree,control⟩ := inv
  obtain ⟨pc,sp,live,⟨k1,k2,k3,k4,k5⟩,⟨conn,stream,pos,limit,addr,state,flags,wire,ext⟩,ans⟩ := control
  have changeAll := allChanges st
  have im := loaded e changeAll
  have canon := e.branches 192 (by decide)
  have queue : c.queue = h::xs := ok.1
  have testOk : ¬c.room q < 17 := ok.2
  try simp [needsClose,bit] at testOk
  have valid : Ready q c := e.valid _ _ path
  have difference : dst s+q.skip+q.capacity - (dst s+c.pos q) = c.room q := by unfold Cursor.pos Cursor.room; bv_omega
  have roomNat : ¬(c.room q).toNat < 17 := ok.2
  have countRead := (e.stack 72 (by decide)).1
  simp [BitVec.lt_def,BitVec.le_def,word,ptr,dst,receipt,arg,buffers,Addresses.stream,Addresses.pos,Addresses.connection,location,
      Edge.src,Edge.dst,resume,BitVec.ofNat_add,BitVec.add_assoc,BitVec.sub_eq_add_neg,
      answer,current,opened,resetCursor,finCursor,afterWrite,Cursor.pos,Cursor.room,read,write,ret,link] at conn stream pos limit addr state flags wire pc sp live k1 k2 k3 k4 k5 im canon testOk difference roomNat countRead ans
  let y := roll t (code q ⟨.advance h xs,c⟩)
  have check : ∀ y : Cpu, y = roll t (code q ⟨.advance h xs,c⟩) →
      Located b t (code q ⟨.advance h xs,c⟩) ∧
      trace t (code q ⟨.advance h xs,c⟩) = traceAt b (ptr s) (frame s) (arg s) (dst s) (receipt s) q ⟨.advance h xs,c⟩ ∧
      (∀ o ∈ traceAt b (ptr s) (frame s) (arg s) (dst s) (receipt s) q ⟨.advance h xs,c⟩, permits r o) ∧
      y.mem = t.mem ∧
      Control b s q (Edge.dst q ⟨.advance h xs,c⟩) y := by
    intro y hy
    let w := roll t ([148, 149] : List (Fin 166))
    have wpc : w.rip = b+602 := by
      change t.rip + 5 + 3 = b+602
      rw [pc,BitVec.add_assoc,BitVec.add_assoc]
      rfl
    have last : y = w.setRip (b+192) := by as_aux_lemma =>
      rw [hy,code]
      rw [show ([148, 149, 150] : List (Fin 166)) = [148, 149] ++ [150] by rfl,roll_append_last]
      exact loopBack w wpc canon
    simp (config := { implicitDefEqProofs := false }) [last,w,code,event,block,traceAt,trace,Located,roll,Control,registers,kept,
      BitVec.lt_def,BitVec.le_def,word,ptr,dst,receipt,arg,buffers,Addresses.stream,Addresses.pos,Addresses.connection,location,
      Edge.src,Edge.dst,resume,BitVec.ofNat_add,BitVec.add_assoc,BitVec.sub_eq_add_neg,
      answer,current,opened,resetCursor,finCursor,afterWrite,Cursor.pos,Cursor.room,read,write,ret,link,
      effect,again,load,store,callEffect,permits,offsets,Cpu.setReg,Regs.set,Regs.get,
      Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,
      OnStreamClose.X86_64.logic_e,OnStreamClose.X86_64.logic_ne,OnStreamClose.X86_64.eqFlag,
      OnStreamClose.X86_64.neFlag,ShellSize.X86_64.trunc_quad,Handle.X86_64.shift,Slot.X86_64.advanced,
      OnStreamClose.X86_64.zero,Cpu.push,Cpu.writeMem,Cpu.getXmm,instructions,sites,
      conn,stream,pos,limit,addr,state,flags,wire,pc,sp,live,k1,k2,k3,k4,k5,im,canon,testOk,difference,roomNat,countRead,ans]
  obtain ⟨loc,tr,perm,mem,ctrl⟩ := check y rfl
  have run : Segment r b t (traceAt b (ptr s) (frame s) (arg s) (dst s) (receipt s) q ⟨.advance h xs,c⟩) y := by
    rw [← tr]
    exact loc.run e.code (tr.symm ▸ perm)
  refine ⟨y,⟨y,run,rfl⟩,?_,?_,ctrl⟩
  · rw [mem]; exact st
  · rw [mem,modelMove s q _ _ ok rfl]; exact agree

end Libp2p.MplexEmit.X86_64
