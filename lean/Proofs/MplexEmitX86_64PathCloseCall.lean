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

@[local simp] private theorem fx69 (back : Val → Cpu → Cpu) (s : Cpu) :
    effectWith back 69 s = load s .rax (s.regs.rsp) 4 := rfl
@[local simp] private theorem fx70 (back : Val → Cpu → Cpu) (s : Cpu) :
    effectWith back 70 s = (s.undefBit.2.setFlags (Flags.logic .q (s.regs.rax &&& 8) s.undefBit.1 s.flags)).setRip (s.rip+6) := rfl
@[local simp] private theorem fx71 (back : Val → Cpu → Cpu) (s : Cpu) :
    effectWith back 71 s = if Cc.eval .e s.flags then s.setRipChecked (s.rip+2+(48)) else s.setRip (s.rip+2) := rfl
@[local simp] private theorem fx72 (back : Val → Cpu → Cpu) (s : Cpu) :
    effectWith back 72 s = (s.undefBit.2.setFlags (Flags.logic .q (s.regs.rax &&& 16) s.undefBit.1 s.flags)).setRip (s.rip+6) := rfl
@[local simp] private theorem fx73 (back : Val → Cpu → Cpu) (s : Cpu) :
    effectWith back 73 s = if Cc.eval .ne s.flags then s.setRipChecked (s.rip+2+(40)) else s.setRip (s.rip+2) := rfl
@[local simp] private theorem fx74 (back : Val → Cpu → Cpu) (s : Cpu) :
    effectWith back 74 s = (s.setReg .q .rcx s.regs.r13).setRip (s.rip+3) := rfl
@[local simp] private theorem fx75 (back : Val → Cpu → Cpu) (s : Cpu) :
    effectWith back 75 s = ((s.setFlags (Flags.sub .q s.regs.rcx s.regs.r12 s.flags)).setReg .q .rcx (s.regs.rcx-s.regs.r12)).setRip (s.rip+3) := rfl
@[local simp] private theorem fx76 (back : Val → Cpu → Cpu) (s : Cpu) :
    effectWith back 76 s = (s.setFlags (Flags.sub .q s.regs.rcx 16 s.flags)).setRip (s.rip+4) := rfl
@[local simp] private theorem fx77 (back : Val → Cpu → Cpu) (s : Cpu) :
    effectWith back 77 s = if Cc.eval .b s.flags then s.setRipChecked (s.rip+6+(317)) else s.setRip (s.rip+6) := rfl
@[local simp] private theorem fx78 (back : Val → Cpu → Cpu) (s : Cpu) :
    effectWith back 78 s = ((s.undefBit.2.setFlags (Flags.logic .q (s.regs.rax &&& 1) s.undefBit.1 s.flags)).setReg .q .rax (s.regs.rax &&& 1)).setRip (s.rip+4) := rfl
@[local simp] private theorem fx79 (back : Val → Cpu → Cpu) (s : Cpu) :
    effectWith back 79 s = ((s.setFlags (Flags.add .q s.regs.rax 3 s.flags)).setReg .q .rax (s.regs.rax+3)).setRip (s.rip+4) := rfl
@[local simp] private theorem fx80 (back : Val → Cpu → Cpu) (s : Cpu) :
    effectWith back 80 s = store s (s.regs.rsp+16) s.regs.rax 5 := rfl
@[local simp] private theorem fx81 (back : Val → Cpu → Cpu) (s : Cpu) :
    effectWith back 81 s = store s (s.regs.rsp+24) 0 9 := rfl
@[local simp] private theorem fx82 (back : Val → Cpu → Cpu) (s : Cpu) :
    effectWith back 82 s = s.setRipChecked (s.rip+2+(41)) := rfl
@[local simp] private theorem fx90 (back : Val → Cpu → Cpu) (s : Cpu) :
    effectWith back 90 s = load s .rsi (s.regs.rsp+8) 5 := rfl
@[local simp] private theorem fx91 (back : Val → Cpu → Cpu) (s : Cpu) :
    effectWith back 91 s = Handle.X86_64.shift s .shl .rsi 3 (s.regs.rsi <<< (3 : Nat)) := rfl
@[local simp] private theorem fx92 (back : Val → Cpu → Cpu) (s : Cpu) :
    effectWith back 92 s = ((s.undefBit.2.setFlags (Flags.logic .q (s.regs.rsi ||| s.mem.readSize .q (s.regs.rsp+16)) s.undefBit.1 s.flags)).setReg .q .rsi (s.regs.rsi ||| s.mem.readSize .q (s.regs.rsp+16))).setRip (s.rip+5) := rfl
@[local simp] private theorem fx93 (back : Val → Cpu → Cpu) (s : Cpu) :
    effectWith back 93 s = load s .rdx (s.regs.rsp+24) 5 := rfl
@[local simp] private theorem fx94 (back : Val → Cpu → Cpu) (s : Cpu) :
    effectWith back 94 s = store s (s.regs.rsp+64) s.regs.rsi 5 := rfl
@[local simp] private theorem fx95 (back : Val → Cpu → Cpu) (s : Cpu) :
    effectWith back 95 s = store s (s.regs.rsp+72) s.regs.rdx 5 := rfl
@[local simp] private theorem fx96 (back : Val → Cpu → Cpu) (s : Cpu) :
    effectWith back 96 s = (s.setReg .q .rdi (s.regs.rsp+64)).setRip (s.rip+5) := rfl
@[local simp] private theorem fx97 (back : Val → Cpu → Cpu) (s : Cpu) :
    effectWith back 97 s = (s.setReg .q .rsi (s.regs.rsp+80)).setRip (s.rip+5) := rfl
@[local simp] private theorem fx98 (back : Val → Cpu → Cpu) (s : Cpu) :
    effectWith back 98 s = callEffect (-1609) s := rfl

private def code (_q : Request) (_e : Edge) : List (Fin 166) := [69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 90, 91, 92, 93, 94, 95, 96, 97, 98]

theorem step_closeCall (e : Boundary r b s q initial) (c : Cursor) :
    Progress r b s q initial ⟨.closeCall,c⟩ := by
  intro rs path ok t inv
  obtain ⟨st,agree,control⟩ := inv
  obtain ⟨pc,sp,live,⟨k1,k2,k3,k4,k5⟩,⟨conn,stream,pos,limit,addr,state,flags,wire,ext⟩,ans⟩ := control
  have changeAll := allChanges st
  have im := loaded e changeAll
  have jump90 := e.branches 365 (by decide)
  have testOk : needsClose c ∧ ¬c.room q < 16 := ok
  try simp [needsClose,bit] at testOk
  obtain ⟨ok1,ok2⟩ := testOk
  obtain ⟨closeBit,unmarked⟩ := ok1
  have valid : Ready q c := e.valid _ _ path
  have difference : dst s+q.skip+q.capacity - (dst s+c.pos q) = c.room q := by unfold Cursor.pos Cursor.room; bv_omega
  have stack := e.stack 0 (by decide)
  have roomNat : ¬(c.room q).toNat < 16 := ok.2
  have canCall := e.childCanonical (Job.header (closing q c))
  have linkW := e.linkW
  have local8 := (e.stack 8 (by decide)).1
  have local16 := (e.stack 16 (by decide)).1
  have local24 := (e.stack 24 (by decide)).1
  have grant0 := (e.stack 16 (by decide)).2
  have old16x0 := stackOther s t.mem (closeHeader c).kind 0 16 (by decide) (by decide) (by decide)
  have old16x8 := stackOther s t.mem (closeHeader c).kind 8 16 (by decide) (by decide) (by decide)
  have old16x24 := stackOther s t.mem (closeHeader c).kind 24 16 (by decide) (by decide) (by decide)
  have set16 := stored t.mem (frame s+word 16) (closeHeader c).kind
  have stable0 : Stable (rest s q) (spills s) (write t.mem (frame s+word 16) (closeHeader c).kind) := st.word (stackRest s q 16 (by decide) (by decide))
  have image0 := loaded e (allChanges stable0)
  have grant1 := (e.stack 24 (by decide)).2
  have old24x0 := stackOther s (write t.mem (frame s+word 16) (closeHeader c).kind) (closeHeader c).length 0 24 (by decide) (by decide) (by decide)
  have old24x8 := stackOther s (write t.mem (frame s+word 16) (closeHeader c).kind) (closeHeader c).length 8 24 (by decide) (by decide) (by decide)
  have old24x16 := stackOther s (write t.mem (frame s+word 16) (closeHeader c).kind) (closeHeader c).length 16 24 (by decide) (by decide) (by decide)
  have set24 := stored (write t.mem (frame s+word 16) (closeHeader c).kind) (frame s+word 24) (closeHeader c).length
  have stable1 : Stable (rest s q) (spills s) (write (write t.mem (frame s+word 16) (closeHeader c).kind) (frame s+word 24) (closeHeader c).length) := stable0.word (stackRest s q 24 (by decide) (by decide))
  have image1 := loaded e (allChanges stable1)
  have grant2 := (e.stack 64 (by decide)).2
  have old64x0 := stackOther s (write (write t.mem (frame s+word 16) (closeHeader c).kind) (frame s+word 24) (closeHeader c).length) (key q (closeHeader c)) 0 64 (by decide) (by decide) (by decide)
  have old64x8 := stackOther s (write (write t.mem (frame s+word 16) (closeHeader c).kind) (frame s+word 24) (closeHeader c).length) (key q (closeHeader c)) 8 64 (by decide) (by decide) (by decide)
  have old64x16 := stackOther s (write (write t.mem (frame s+word 16) (closeHeader c).kind) (frame s+word 24) (closeHeader c).length) (key q (closeHeader c)) 16 64 (by decide) (by decide) (by decide)
  have old64x24 := stackOther s (write (write t.mem (frame s+word 16) (closeHeader c).kind) (frame s+word 24) (closeHeader c).length) (key q (closeHeader c)) 24 64 (by decide) (by decide) (by decide)
  have set64 := stored (write (write t.mem (frame s+word 16) (closeHeader c).kind) (frame s+word 24) (closeHeader c).length) (frame s+word 64) (key q (closeHeader c))
  have stable2 : Stable (rest s q) (spills s) (write (write (write t.mem (frame s+word 16) (closeHeader c).kind) (frame s+word 24) (closeHeader c).length) (frame s+word 64) (key q (closeHeader c))) := stable1.word (stackRest s q 64 (by decide) (by decide))
  have image2 := loaded e (allChanges stable2)
  have grant3 := (e.stack 72 (by decide)).2
  have old72x0 := stackOther s (write (write (write t.mem (frame s+word 16) (closeHeader c).kind) (frame s+word 24) (closeHeader c).length) (frame s+word 64) (key q (closeHeader c))) (closeHeader c).length 0 72 (by decide) (by decide) (by decide)
  have old72x8 := stackOther s (write (write (write t.mem (frame s+word 16) (closeHeader c).kind) (frame s+word 24) (closeHeader c).length) (frame s+word 64) (key q (closeHeader c))) (closeHeader c).length 8 72 (by decide) (by decide) (by decide)
  have old72x16 := stackOther s (write (write (write t.mem (frame s+word 16) (closeHeader c).kind) (frame s+word 24) (closeHeader c).length) (frame s+word 64) (key q (closeHeader c))) (closeHeader c).length 16 72 (by decide) (by decide) (by decide)
  have old72x24 := stackOther s (write (write (write t.mem (frame s+word 16) (closeHeader c).kind) (frame s+word 24) (closeHeader c).length) (frame s+word 64) (key q (closeHeader c))) (closeHeader c).length 24 72 (by decide) (by decide) (by decide)
  have skip72x64 := stackOther s (write (write (write t.mem (frame s+word 16) (closeHeader c).kind) (frame s+word 24) (closeHeader c).length) (frame s+word 64) (key q (closeHeader c))) (closeHeader c).length 64 72 (by decide) (by decide) (by decide)
  have set72 := stored (write (write (write t.mem (frame s+word 16) (closeHeader c).kind) (frame s+word 24) (closeHeader c).length) (frame s+word 64) (key q (closeHeader c))) (frame s+word 72) (closeHeader c).length
  have stable3 : Stable (rest s q) (spills s) (write (write (write (write t.mem (frame s+word 16) (closeHeader c).kind) (frame s+word 24) (closeHeader c).length) (frame s+word 64) (key q (closeHeader c))) (frame s+word 72) (closeHeader c).length) := stable2.word (stackRest s q 72 (by decide) (by decide))
  have image3 := loaded e (allChanges stable3)
  have link0 := linkSkip s (write (write (write (write t.mem (frame s+word 16) (closeHeader c).kind) (frame s+word 24) (closeHeader c).length) (frame s+word 64) (key q (closeHeader c))) (frame s+word 72) (closeHeader c).length) (resume b (⟨.closeCall,c⟩ : Edge).op) 0 (by decide)
  have link8 := linkSkip s (write (write (write (write t.mem (frame s+word 16) (closeHeader c).kind) (frame s+word 24) (closeHeader c).length) (frame s+word 64) (key q (closeHeader c))) (frame s+word 72) (closeHeader c).length) (resume b (⟨.closeCall,c⟩ : Edge).op) 8 (by decide)
  have link16 := linkSkip s (write (write (write (write t.mem (frame s+word 16) (closeHeader c).kind) (frame s+word 24) (closeHeader c).length) (frame s+word 64) (key q (closeHeader c))) (frame s+word 72) (closeHeader c).length) (resume b (⟨.closeCall,c⟩ : Edge).op) 16 (by decide)
  have link24 := linkSkip s (write (write (write (write t.mem (frame s+word 16) (closeHeader c).kind) (frame s+word 24) (closeHeader c).length) (frame s+word 64) (key q (closeHeader c))) (frame s+word 72) (closeHeader c).length) (resume b (⟨.closeCall,c⟩ : Edge).op) 24 (by decide)
  have link64 := linkSkip s (write (write (write (write t.mem (frame s+word 16) (closeHeader c).kind) (frame s+word 24) (closeHeader c).length) (frame s+word 64) (key q (closeHeader c))) (frame s+word 72) (closeHeader c).length) (resume b (⟨.closeCall,c⟩ : Edge).op) 64 (by decide)
  have link72 := linkSkip s (write (write (write (write t.mem (frame s+word 16) (closeHeader c).kind) (frame s+word 24) (closeHeader c).length) (frame s+word 64) (key q (closeHeader c))) (frame s+word 72) (closeHeader c).length) (resume b (⟨.closeCall,c⟩ : Edge).op) 72 (by decide)
  have retAt := stored (write (write (write (write t.mem (frame s+word 16) (closeHeader c).kind) (frame s+word 24) (closeHeader c).length) (frame s+word 64) (key q (closeHeader c))) (frame s+word 72) (closeHeader c).length) (link s) (resume b (⟨.closeCall,c⟩ : Edge).op)
  have stableLink : Stable (rest s q) (spills s) (write (write (write (write (write t.mem (frame s+word 16) (closeHeader c).kind) (frame s+word 24) (closeHeader c).length) (frame s+word 64) (key q (closeHeader c))) (frame s+word 72) (closeHeader c).length) (link s) (resume b (⟨.closeCall,c⟩ : Edge).op)) := stable3.word (fun a l => Or.inr (Or.inl (linkNested s a l)))
  simp [BitVec.lt_def,BitVec.le_def,word,ptr,dst,receipt,arg,buffers,Addresses.stream,Addresses.pos,Addresses.connection,location,
      Edge.src,Edge.dst,resume,BitVec.ofNat_add,BitVec.add_assoc,BitVec.sub_eq_add_neg,
      answer,current,opened,resetCursor,finCursor,afterWrite,Cursor.pos,Cursor.room,read,write,ret,link,Invocation.first,Invocation.second,Invocation.third,Addresses.body,instanceAt,context,target,mplex_headerBase,chunk_takeBase,take,payload,reset,closing,opening,writing,key,dataHeader,resetHeader,closeHeader,openHeader,side,bit] at conn stream pos limit addr state flags wire pc sp live k1 k2 k3 k4 k5 im jump90 ok2 closeBit unmarked difference stack roomNat canCall linkW local8 local16 local24 grant0 old16x0 old16x8 old16x24 set16 image0 grant1 old24x0 old24x8 old24x16 set24 image1 grant2 old64x0 old64x8 old64x16 old64x24 set64 image2 grant3 old72x0 old72x8 old72x16 old72x24 skip72x64 set72 image3 link0 link8 link16 link24 link64 link72 retAt
  let y := roll t (code q ⟨.closeCall,c⟩)
  have check : ∀ y : Cpu, y = roll t (code q ⟨.closeCall,c⟩) →
      Located b t (code q ⟨.closeCall,c⟩) ∧
      trace t (code q ⟨.closeCall,c⟩) = traceAt b (ptr s) (frame s) (arg s) (dst s) (receipt s) q ⟨.closeCall,c⟩ ∧
      (∀ o ∈ traceAt b (ptr s) (frame s) (arg s) (dst s) (receipt s) q ⟨.closeCall,c⟩, permits r o) ∧
      y.mem = (write (write (write (write (write t.mem (frame s+word 16) (closeHeader c).kind) (frame s+word 24) (closeHeader c).length) (frame s+word 64) (key q (closeHeader c))) (frame s+word 72) (closeHeader c).length) (link s) (resume b (⟨.closeCall,c⟩ : Edge).op)) ∧
      kept s y ∧ registers s q y (Edge.dst q ⟨.closeCall,c⟩) ∧
      Args (instanceAt b s q ⟨.closeCall,c⟩ (Job.header (closing q c))) y ∧ packed (instanceAt b s q ⟨.closeCall,c⟩ (Job.header (closing q c))) (read y.mem) (buffers s).args := by
    intro y hy
    simp (config := { implicitDefEqProofs := false }) [hy,code,event,block,traceAt,trace,Located,roll,Control,registers,kept,
      BitVec.lt_def,BitVec.le_def,word,ptr,dst,receipt,arg,buffers,Addresses.stream,Addresses.pos,Addresses.connection,location,
      Edge.src,Edge.dst,resume,BitVec.ofNat_add,BitVec.add_assoc,BitVec.sub_eq_add_neg,
      answer,current,opened,resetCursor,finCursor,afterWrite,Cursor.pos,Cursor.room,read,write,ret,link,
      effect,again,load,store,callEffect,permits,offsets,Cpu.setReg,Regs.set,Regs.get,
      Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,
      OnStreamClose.X86_64.logic_e,OnStreamClose.X86_64.logic_ne,OnStreamClose.X86_64.eqFlag,
      OnStreamClose.X86_64.neFlag,ShellSize.X86_64.trunc_quad,Handle.X86_64.shift,Slot.X86_64.advanced,
      OnStreamClose.X86_64.zero,Cpu.push,Cpu.writeMem,Cpu.getXmm,instructions,sites,Invocation.first,Invocation.second,Invocation.third,Addresses.body,instanceAt,context,target,mplex_headerBase,chunk_takeBase,take,payload,reset,closing,opening,writing,key,dataHeader,resetHeader,closeHeader,openHeader,side,bit,PeerEvict.X86_64.carry,Args,packed,removeBase,BitVec.ofNat_toNat,HeapFree.word,select,
      conn,stream,pos,limit,addr,state,flags,wire,pc,sp,live,k1,k2,k3,k4,k5,im,jump90,ok2,closeBit,unmarked,difference,stack,roomNat,Nat.not_lt.mpr roomNat,canCall,linkW,local8,local16,local24,grant0,old16x0,old16x8,old16x24,set16,image0,grant1,old24x0,old24x8,old24x16,set24,image1,grant2,old64x0,old64x8,old64x16,old64x24,set64,image2,grant3,old72x0,old72x8,old72x16,old72x24,skip72x64,set72,image3,link0,link8,link16,link24,link64,link72,retAt]
  obtain ⟨loc,tr,perm,mem,ctrl⟩ := check y rfl
  have run : Segment r b t (traceAt b (ptr s) (frame s) (arg s) (dst s) (receipt s) q ⟨.closeCall,c⟩) y := by
    rw [← tr]
    exact loc.run e.code (tr.symm ▸ perm)
  obtain ⟨keptY,regsY,argsY,packY⟩ := ctrl
  have stableY : Stable (rest s q) (spills s) y.mem := by rw [mem]; exact stableLink
  have agreeY : Agree (scratch s) (beforeCall s q rs ⟨.closeCall,c⟩) y.mem := by
    rw [mem,modelCall]
    exact (((((agree.localStore (privateOf (stackStore s 16 (by decide))) (closeHeader c).kind).localStore (privateOf (stackStore s 24 (by decide))) (closeHeader c).length).localStore (privateOf (stackStore s 64 (by decide))) (key q (closeHeader c))).localStore (privateOf (stackStore s 72 (by decide))) (closeHeader c).length).localStore (privateOf (fun a l => Or.inr (linkNested s a l))) (resume b (⟨.closeCall,c⟩ : Edge).op))
  obtain ⟨u,child,next⟩ := continueCall e path ok (j:=(Job.header (closing q c))) rfl stableY keptY regsY argsY packY (by intro eq; cases eq) agreeY
  exact ⟨u,⟨y,run,child⟩,next⟩

end Libp2p.MplexEmit.X86_64
