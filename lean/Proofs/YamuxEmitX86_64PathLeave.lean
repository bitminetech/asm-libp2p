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

@[local simp] private theorem fx218 (back : Cpu → Cpu) (s : Cpu) :
    effectWith back 218 s = load s .rax (s.regs.rsp) 4 := rfl
@[local simp] private theorem fx219 (back : Cpu → Cpu) (s : Cpu) :
    effectWith back 219 s = store s (s.regs.rbp+24) s.regs.rax 4 := rfl
@[local simp] private theorem fx220 (back : Cpu → Cpu) (s : Cpu) :
    effectWith back 220 s = ((s.setFlags (Flags.sub .q s.regs.r12 (s.mem.readSize .q (s.regs.rsp+24)) s.flags)).setReg .q .r12 (s.regs.r12-(s.mem.readSize .q (s.regs.rsp+24)))).setRip (s.rip+5) := rfl
@[local simp] private theorem fx221 (back : Cpu → Cpu) (s : Cpu) :
    effectWith back 221 s = store s (s.regs.r14) s.regs.r12 3 := rfl
@[local simp] private theorem fx222 (back : Cpu → Cpu) (s : Cpu) :
    effectWith back 222 s = OnStreamClose.X86_64.zero s .rax 2 := rfl
@[local simp] private theorem fx223 (back : Cpu → Cpu) (s : Cpu) :
    effectWith back 223 s = ((s.setFlags (Flags.add .q s.regs.rsp 104 s.flags)).setReg .q .rsp (s.regs.rsp+104)).setRip (s.rip+4) := rfl
@[local simp] private theorem fx224 (back : Cpu → Cpu) (s : Cpu) :
    effectWith back 224 s = ((s.setReg .q .rsp (s.regs.rsp+8)).setReg .q .r15 (s.mem.readSize .q s.regs.rsp)).setRip (s.rip+2) := rfl
@[local simp] private theorem fx225 (back : Cpu → Cpu) (s : Cpu) :
    effectWith back 225 s = ((s.setReg .q .rsp (s.regs.rsp+8)).setReg .q .r14 (s.mem.readSize .q s.regs.rsp)).setRip (s.rip+2) := rfl
@[local simp] private theorem fx226 (back : Cpu → Cpu) (s : Cpu) :
    effectWith back 226 s = ((s.setReg .q .rsp (s.regs.rsp+8)).setReg .q .r13 (s.mem.readSize .q s.regs.rsp)).setRip (s.rip+2) := rfl
@[local simp] private theorem fx227 (back : Cpu → Cpu) (s : Cpu) :
    effectWith back 227 s = ((s.setReg .q .rsp (s.regs.rsp+8)).setReg .q .r12 (s.mem.readSize .q s.regs.rsp)).setRip (s.rip+2) := rfl
@[local simp] private theorem fx228 (back : Cpu → Cpu) (s : Cpu) :
    effectWith back 228 s = ((s.setReg .q .rsp (s.regs.rsp+8)).setReg .q .rbp (s.mem.readSize .q s.regs.rsp)).setRip (s.rip+1) := rfl
@[local simp] private theorem fx229 (back : Cpu → Cpu) (s : Cpu) :
    effectWith back 229 s = ((s.setReg .q .rsp (s.regs.rsp+8)).setReg .q .rbx (s.mem.readSize .q s.regs.rsp)).setRip (s.rip+1) := rfl
@[local simp] private theorem fx230 (back : Cpu → Cpu) (s : Cpu) :
    effectWith back 230 s = (s.setReg .q .rsp (s.regs.rsp+8)).setRip (s.mem.readSize .q s.regs.rsp) := rfl

theorem step_leave (e : Boundary r b s q initial) (c : Cursor) :
    Progress r b s q initial ⟨.leave,c⟩ := by
  intro rs path ok t inv
  obtain ⟨st,agree,control⟩ := inv
  obtain ⟨pc,sp,live,⟨k1,k2,k3,k4,k5⟩,⟨conn,stream,pos,limit,addr,state,flags,wire,start,ext⟩,ans⟩ := control
  have changeAll := allChanges st
  have im := loaded e changeAll
  have valid : Ready q c := e.valid _ _ path
  have countEq : dst s+(q.skip+c.used) - (dst s+q.skip) = c.used := by bv_omega
  have flagWrite := (e.stateRights _ (streamField valid 24 (by decide) (by decide)).2).2
  have stable1 : Stable (rest s q) (spills s) (write t.mem (ptr s+word (q.slot+24)) c.flags) := st.word (stateWord s q _ (streamField valid 24 (by decide) (by decide)))
  have im1 := loaded e (allChanges stable1)
  have outputWrite := e.receiptWrite
  have stable2 : Stable (rest s q) (spills s) (write (write t.mem (ptr s+word (q.slot+24)) c.flags) (receipt s) c.used) := stable1.word (fun _ g => Or.inr (Or.inr (Or.inr (.inl g))))
  have im2 := loaded e (allChanges stable2)
  have flagRead := (e.stack 0 (by decide)).1
  have positionRead := (e.stack 24 (by decide)).1
  have position := stackSkip e t.mem c.flags 24 _ (by decide) (streamField valid 24 (by decide) (by decide))
  have grantReturn := e.returnR
  have canonicalRet := e.canonicalRet
  have retRead : read (write (write t.mem (ptr s+word (q.slot+24)) c.flags) (receipt s) c.used) s.regs.rsp = ret s :=
    readAside (sameCells (allChanges stable2)) (fun _ l h => (e.separate _ h).2 l)
  have read144 := (e.stack 144 (by decide)).1
  have read136 := (e.stack 136 (by decide)).1
  have read128 := (e.stack 128 (by decide)).1
  have read120 := (e.stack 120 (by decide)).1
  have read112 := (e.stack 112 (by decide)).1
  have read104 := (e.stack 104 (by decide)).1
  obtain ⟨save144,save136,save128,save120,save112,save104⟩ := restored e stable2
  simp [BitVec.lt_def,BitVec.le_def,word,ptr,dst,receipt,arg,buffers,Addresses.stream,Addresses.pos,Addresses.connection,location,
      Edge.src,Edge.dst,resume,BitVec.ofNat_add,BitVec.add_assoc,
      answer,opened,granted,resetCursor,finCursor,afterWrite,Cursor.pos,Cursor.room,read,write,ret,link,frame] at conn stream pos limit addr state flags wire start pc sp live k1 k2 k3 k4 k5 im countEq flagWrite im1 outputWrite im2 flagRead positionRead position grantReturn canonicalRet retRead read144 read136 read128 read120 read112 read104 save144 save136 save128 save120 save112 save104
  have endSP (w : Word) : w-152#64+160#64 = w+8#64 := by bv_omega
  let y := roll t (code q ⟨.leave,c⟩)
  have check : ∀ y : Cpu, y = roll t (code q ⟨.leave,c⟩) →
      Located b t (code q ⟨.leave,c⟩) ∧
      trace t (code q ⟨.leave,c⟩) = traceAt b (ptr s) (frame s) (arg s) (dst s) (receipt s) q ⟨.leave,c⟩ ∧
      (∀ o ∈ traceAt b (ptr s) (frame s) (arg s) (dst s) (receipt s) q ⟨.leave,c⟩, permits r o) ∧
      y.mem = (write (write t.mem (ptr s+word (q.slot+24)) c.flags) (receipt s) c.used) ∧
      y.regs.rax = 0 ∧ ChunkTake.X86_64.Preserved s y := by
    intro y hy
    simp (config := { implicitDefEqProofs := false }) [hy,BitVec.sub_add_cancel,endSP,code,event,traceAt,trace,Located,roll,Control,registers,kept,
      BitVec.lt_def,BitVec.le_def,word,ptr,dst,receipt,arg,buffers,Addresses.stream,Addresses.pos,Addresses.connection,location,
      Edge.src,Edge.dst,resume,BitVec.ofNat_add,BitVec.add_assoc,
      answer,opened,granted,resetCursor,finCursor,afterWrite,Cursor.pos,Cursor.room,read,write,ret,link,
      effect,again,load,store,callEffect,permits,offsets,Cpu.setReg,Regs.set,Regs.get,
      Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,
      OnStreamClose.X86_64.logic_e,OnStreamClose.X86_64.logic_ne,OnStreamClose.X86_64.eqFlag,
      OnStreamClose.X86_64.neFlag,ShellSize.X86_64.trunc_quad,Handle.X86_64.shift,Slot.X86_64.advanced,
      OnStreamClose.X86_64.zero,Cpu.push,Cpu.writeMem,Cpu.getXmm,instructions,sites,frame,ChunkTake.X86_64.Preserved,ChunkTake.X86_64.Kept,ChunkTake.X86_64.ret,
      conn,stream,pos,limit,addr,state,flags,wire,start,pc,sp,live,k1,k2,k3,k4,k5,im,countEq,flagWrite,im1,outputWrite,im2,flagRead,positionRead,position,grantReturn,canonicalRet,retRead,read144,read136,read128,read120,read112,read104,save144,save136,save128,save120,save112,save104]
  obtain ⟨loc,tr,perm,mem,ctrl⟩ := check y rfl
  have run : Segment r b t (traceAt b (ptr s) (frame s) (arg s) (dst s) (receipt s) q ⟨.leave,c⟩) y := by
    rw [← tr]
    exact loc.run e.code (tr.symm ▸ perm)
  obtain ⟨status,preserved⟩ := ctrl
  refine ⟨y,⟨y,run,rfl⟩,⟨status,preserved,foot (by rw [mem]; exact stable2)⟩,?_⟩
  rw [mem,modelMove s q _ _ ok rfl]
  simpa only [edits,writer,buffers,Addresses.stream,word,BitVec.ofNat_add,BitVec.add_assoc] using
    ((agree.word (ptr s+word (q.slot+24)) c.flags).word (receipt s) c.used)

end Libp2p.YamuxEmit.X86_64
