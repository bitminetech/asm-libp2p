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

@[local simp] private theorem fx133 (back : Val → Cpu → Cpu) (s : Cpu) :
    effectWith back 133 s = (s.setReg .q .rdi s.regs.rbp).setRip (s.rip+3) := rfl
@[local simp] private theorem fx134 (back : Val → Cpu → Cpu) (s : Cpu) :
    effectWith back 134 s = (s.setReg .q .rsi s.regs.r12).setRip (s.rip+3) := rfl
@[local simp] private theorem fx135 (back : Val → Cpu → Cpu) (s : Cpu) :
    effectWith back 135 s = load s .rdx (s.regs.rsp+24) 5 := rfl
@[local simp] private theorem fx136 (back : Val → Cpu → Cpu) (s : Cpu) :
    effectWith back 136 s = load s .rax (s.regs.rdi+88) 4 := rfl
@[local simp] private theorem fx137 (back : Val → Cpu → Cpu) (s : Cpu) :
    effectWith back 137 s = ((s.setFlags (Flags.sub .q s.regs.rdi s.regs.r15 s.flags)).setReg .q .rdi (s.regs.rdi-s.regs.r15)).setRip (s.rip+3) := rfl
@[local simp] private theorem fx138 (back : Val → Cpu → Cpu) (s : Cpu) :
    effectWith back 138 s = store s (s.regs.rsp+64) s.regs.rax 5 := rfl
@[local simp] private theorem fx139 (back : Val → Cpu → Cpu) (s : Cpu) :
    effectWith back 139 s = store s (s.regs.rsp+72) s.regs.rdx 5 := rfl
@[local simp] private theorem fx140 (back : Val → Cpu → Cpu) (s : Cpu) :
    effectWith back 140 s = store s (s.regs.rsp+80) s.regs.rdi 5 := rfl
@[local simp] private theorem fx141 (back : Val → Cpu → Cpu) (s : Cpu) :
    effectWith back 141 s = (s.setReg .q .rdx s.regs.rsi).setRip (s.rip+3) := rfl
@[local simp] private theorem fx142 (back : Val → Cpu → Cpu) (s : Cpu) :
    effectWith back 142 s = ((s.undefBit.2.setFlags (Flags.logic .q (s.regs.rsi &&& 7) s.undefBit.1 s.flags)).setReg .q .rsi (s.regs.rsi &&& 7)).setRip (s.rip+4) := rfl
@[local simp] private theorem fx143 (back : Val → Cpu → Cpu) (s : Cpu) :
    effectWith back 143 s = store s (s.regs.rsp+88) s.regs.rsi 5 := rfl
@[local simp] private theorem fx144 (back : Val → Cpu → Cpu) (s : Cpu) :
    effectWith back 144 s = ((s.undefBit.2.setFlags (Flags.logic .q (s.regs.rdx &&& (-8)) s.undefBit.1 s.flags)).setReg .q .rdx (s.regs.rdx &&& (-8))).setRip (s.rip+4) := rfl
@[local simp] private theorem fx145 (back : Val → Cpu → Cpu) (s : Cpu) :
    effectWith back 145 s = (s.setReg .q .rdi s.regs.r15).setRip (s.rip+3) := rfl
@[local simp] private theorem fx146 (back : Val → Cpu → Cpu) (s : Cpu) :
    effectWith back 146 s = (s.setReg .q .rsi (s.regs.rsp+64)).setRip (s.rip+5) := rfl
@[local simp] private theorem fx147 (back : Val → Cpu → Cpu) (s : Cpu) :
    effectWith back 147 s = callEffect (-1746) s := rfl

private def code (_q : Request) (_e : Edge) : List (Fin 166) := [133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147]

theorem step_takeCall (e : Boundary r b s q initial) (c : Cursor) (h : Chunk) (xs : List Chunk) :
    Progress r b s q initial ⟨.takeCall h xs,c⟩ := by
  intro rs path ok t inv
  obtain ⟨st,agree,control⟩ := inv
  obtain ⟨pc,sp,live,⟨k1,k2,k3,k4,k5⟩,⟨conn,stream,pos,limit,addr,state,flags,wire,ext⟩,ans⟩ := control
  have changeAll := allChanges st
  have im := loaded e changeAll
  have queue : c.queue = h::xs := ok.1
  have testOk : ¬c.room q < 17 := ok.2
  try simp [needsClose,bit] at testOk
  have valid : Ready q c := e.valid _ _ path
  have difference : dst s+q.skip+q.capacity - (dst s+c.pos q) = c.room q := by unfold Cursor.pos Cursor.room; bv_omega
  have roomNat : ¬(c.room q).toNat < 17 := ok.2
  have canCall := e.childCanonical (Job.consume (payload q c h) (take q c h))
  have linkW := e.linkW
  have md : Metadata (read t.mem) (buffers s) q c := fields e path True.intro agree
  have headAt := md.head.trans (headFacts valid queue).1
  have perm88 := (e.stateRights _ (streamField valid 88 (by decide) (by decide)).2).1
  have shiftEq := bodyShift (pos:=c.pos q) (size:=Header.size q (dataHeader q c h)) e.outputAlign
  have lenRead := (e.stack 24 (by decide)).1
  have grant0 := (e.stack 64 (by decide)).2
  have old64x0 := stackOther s t.mem h.heap.offset 0 64 (by decide) (by decide) (by decide)
  have old64x8 := stackOther s t.mem h.heap.offset 8 64 (by decide) (by decide) (by decide)
  have old64x16 := stackOther s t.mem h.heap.offset 16 64 (by decide) (by decide) (by decide)
  have old64x24 := stackOther s t.mem h.heap.offset 24 64 (by decide) (by decide) (by decide)
  have set64 := stored t.mem (frame s+word 64) h.heap.offset
  have stable0 : Stable (rest s q) (spills s) (write t.mem (frame s+word 64) h.heap.offset) := st.word (stackRest s q 64 (by decide) (by decide))
  have image0 := loaded e (allChanges stable0)
  have grant1 := (e.stack 72 (by decide)).2
  have old72x0 := stackOther s (write t.mem (frame s+word 64) h.heap.offset) (amount q c h) 0 72 (by decide) (by decide) (by decide)
  have old72x8 := stackOther s (write t.mem (frame s+word 64) h.heap.offset) (amount q c h) 8 72 (by decide) (by decide) (by decide)
  have old72x16 := stackOther s (write t.mem (frame s+word 64) h.heap.offset) (amount q c h) 16 72 (by decide) (by decide) (by decide)
  have old72x24 := stackOther s (write t.mem (frame s+word 64) h.heap.offset) (amount q c h) 24 72 (by decide) (by decide) (by decide)
  have skip72x64 := stackOther s (write t.mem (frame s+word 64) h.heap.offset) (amount q c h) 64 72 (by decide) (by decide) (by decide)
  have set72 := stored (write t.mem (frame s+word 64) h.heap.offset) (frame s+word 72) (amount q c h)
  have stable1 : Stable (rest s q) (spills s) (write (write t.mem (frame s+word 64) h.heap.offset) (frame s+word 72) (amount q c h)) := stable0.word (stackRest s q 72 (by decide) (by decide))
  have image1 := loaded e (allChanges stable1)
  have grant2 := (e.stack 80 (by decide)).2
  have old80x0 := stackOther s (write (write t.mem (frame s+word 64) h.heap.offset) (frame s+word 72) (amount q c h)) (word q.slot) 0 80 (by decide) (by decide) (by decide)
  have old80x8 := stackOther s (write (write t.mem (frame s+word 64) h.heap.offset) (frame s+word 72) (amount q c h)) (word q.slot) 8 80 (by decide) (by decide) (by decide)
  have old80x16 := stackOther s (write (write t.mem (frame s+word 64) h.heap.offset) (frame s+word 72) (amount q c h)) (word q.slot) 16 80 (by decide) (by decide) (by decide)
  have old80x24 := stackOther s (write (write t.mem (frame s+word 64) h.heap.offset) (frame s+word 72) (amount q c h)) (word q.slot) 24 80 (by decide) (by decide) (by decide)
  have skip80x64 := stackOther s (write (write t.mem (frame s+word 64) h.heap.offset) (frame s+word 72) (amount q c h)) (word q.slot) 64 80 (by decide) (by decide) (by decide)
  have skip80x72 := stackOther s (write (write t.mem (frame s+word 64) h.heap.offset) (frame s+word 72) (amount q c h)) (word q.slot) 72 80 (by decide) (by decide) (by decide)
  have set80 := stored (write (write t.mem (frame s+word 64) h.heap.offset) (frame s+word 72) (amount q c h)) (frame s+word 80) (word q.slot)
  have stable2 : Stable (rest s q) (spills s) (write (write (write t.mem (frame s+word 64) h.heap.offset) (frame s+word 72) (amount q c h)) (frame s+word 80) (word q.slot)) := stable1.word (stackRest s q 80 (by decide) (by decide))
  have image2 := loaded e (allChanges stable2)
  have grant3 := (e.stack 88 (by decide)).2
  have old88x0 := stackOther s (write (write (write t.mem (frame s+word 64) h.heap.offset) (frame s+word 72) (amount q c h)) (frame s+word 80) (word q.slot)) (word (take q c h).shift) 0 88 (by decide) (by decide) (by decide)
  have old88x8 := stackOther s (write (write (write t.mem (frame s+word 64) h.heap.offset) (frame s+word 72) (amount q c h)) (frame s+word 80) (word q.slot)) (word (take q c h).shift) 8 88 (by decide) (by decide) (by decide)
  have old88x16 := stackOther s (write (write (write t.mem (frame s+word 64) h.heap.offset) (frame s+word 72) (amount q c h)) (frame s+word 80) (word q.slot)) (word (take q c h).shift) 16 88 (by decide) (by decide) (by decide)
  have old88x24 := stackOther s (write (write (write t.mem (frame s+word 64) h.heap.offset) (frame s+word 72) (amount q c h)) (frame s+word 80) (word q.slot)) (word (take q c h).shift) 24 88 (by decide) (by decide) (by decide)
  have skip88x64 := stackOther s (write (write (write t.mem (frame s+word 64) h.heap.offset) (frame s+word 72) (amount q c h)) (frame s+word 80) (word q.slot)) (word (take q c h).shift) 64 88 (by decide) (by decide) (by decide)
  have skip88x72 := stackOther s (write (write (write t.mem (frame s+word 64) h.heap.offset) (frame s+word 72) (amount q c h)) (frame s+word 80) (word q.slot)) (word (take q c h).shift) 72 88 (by decide) (by decide) (by decide)
  have skip88x80 := stackOther s (write (write (write t.mem (frame s+word 64) h.heap.offset) (frame s+word 72) (amount q c h)) (frame s+word 80) (word q.slot)) (word (take q c h).shift) 80 88 (by decide) (by decide) (by decide)
  have set88 := stored (write (write (write t.mem (frame s+word 64) h.heap.offset) (frame s+word 72) (amount q c h)) (frame s+word 80) (word q.slot)) (frame s+word 88) (word (take q c h).shift)
  have stable3 : Stable (rest s q) (spills s) (write (write (write (write t.mem (frame s+word 64) h.heap.offset) (frame s+word 72) (amount q c h)) (frame s+word 80) (word q.slot)) (frame s+word 88) (word (take q c h).shift)) := stable2.word (stackRest s q 88 (by decide) (by decide))
  have image3 := loaded e (allChanges stable3)
  have link0 := linkSkip s (write (write (write (write t.mem (frame s+word 64) h.heap.offset) (frame s+word 72) (amount q c h)) (frame s+word 80) (word q.slot)) (frame s+word 88) (word (take q c h).shift)) (resume b (⟨.takeCall h xs,c⟩ : Edge).op) 0 (by decide)
  have link8 := linkSkip s (write (write (write (write t.mem (frame s+word 64) h.heap.offset) (frame s+word 72) (amount q c h)) (frame s+word 80) (word q.slot)) (frame s+word 88) (word (take q c h).shift)) (resume b (⟨.takeCall h xs,c⟩ : Edge).op) 8 (by decide)
  have link16 := linkSkip s (write (write (write (write t.mem (frame s+word 64) h.heap.offset) (frame s+word 72) (amount q c h)) (frame s+word 80) (word q.slot)) (frame s+word 88) (word (take q c h).shift)) (resume b (⟨.takeCall h xs,c⟩ : Edge).op) 16 (by decide)
  have link24 := linkSkip s (write (write (write (write t.mem (frame s+word 64) h.heap.offset) (frame s+word 72) (amount q c h)) (frame s+word 80) (word q.slot)) (frame s+word 88) (word (take q c h).shift)) (resume b (⟨.takeCall h xs,c⟩ : Edge).op) 24 (by decide)
  have link64 := linkSkip s (write (write (write (write t.mem (frame s+word 64) h.heap.offset) (frame s+word 72) (amount q c h)) (frame s+word 80) (word q.slot)) (frame s+word 88) (word (take q c h).shift)) (resume b (⟨.takeCall h xs,c⟩ : Edge).op) 64 (by decide)
  have link72 := linkSkip s (write (write (write (write t.mem (frame s+word 64) h.heap.offset) (frame s+word 72) (amount q c h)) (frame s+word 80) (word q.slot)) (frame s+word 88) (word (take q c h).shift)) (resume b (⟨.takeCall h xs,c⟩ : Edge).op) 72 (by decide)
  have link80 := linkSkip s (write (write (write (write t.mem (frame s+word 64) h.heap.offset) (frame s+word 72) (amount q c h)) (frame s+word 80) (word q.slot)) (frame s+word 88) (word (take q c h).shift)) (resume b (⟨.takeCall h xs,c⟩ : Edge).op) 80 (by decide)
  have link88 := linkSkip s (write (write (write (write t.mem (frame s+word 64) h.heap.offset) (frame s+word 72) (amount q c h)) (frame s+word 80) (word q.slot)) (frame s+word 88) (word (take q c h).shift)) (resume b (⟨.takeCall h xs,c⟩ : Edge).op) 88 (by decide)
  have retAt := stored (write (write (write (write t.mem (frame s+word 64) h.heap.offset) (frame s+word 72) (amount q c h)) (frame s+word 80) (word q.slot)) (frame s+word 88) (word (take q c h).shift)) (link s) (resume b (⟨.takeCall h xs,c⟩ : Edge).op)
  have stableLink : Stable (rest s q) (spills s) (write (write (write (write (write t.mem (frame s+word 64) h.heap.offset) (frame s+word 72) (amount q c h)) (frame s+word 80) (word q.slot)) (frame s+word 88) (word (take q c h).shift)) (link s) (resume b (⟨.takeCall h xs,c⟩ : Edge).op)) := stable3.word (fun a l => Or.inr (Or.inl (linkNested s a l)))
  simp [BitVec.lt_def,BitVec.le_def,word,ptr,dst,receipt,arg,buffers,Addresses.stream,Addresses.pos,Addresses.connection,location,
      Edge.src,Edge.dst,resume,BitVec.ofNat_add,BitVec.add_assoc,BitVec.sub_eq_add_neg,
      answer,current,opened,resetCursor,finCursor,afterWrite,Cursor.pos,Cursor.room,read,write,ret,link,Invocation.first,Invocation.second,Invocation.third,Addresses.body,instanceAt,context,target,mplex_headerBase,chunk_takeBase,take,payload,reset,closing,opening,writing,key,dataHeader,resetHeader,closeHeader,openHeader,side,bit] at conn stream pos limit addr state flags wire pc sp live k1 k2 k3 k4 k5 im testOk difference roomNat canCall linkW headAt perm88 shiftEq lenRead ext grant0 old64x0 old64x8 old64x16 old64x24 set64 image0 grant1 old72x0 old72x8 old72x16 old72x24 skip72x64 set72 image1 grant2 old80x0 old80x8 old80x16 old80x24 skip80x64 skip80x72 set80 image2 grant3 old88x0 old88x8 old88x16 old88x24 skip88x64 skip88x72 skip88x80 set88 image3 link0 link8 link16 link24 link64 link72 link80 link88 retAt
  let y := roll t (code q ⟨.takeCall h xs,c⟩)
  have check : ∀ y : Cpu, y = roll t (code q ⟨.takeCall h xs,c⟩) →
      Located b t (code q ⟨.takeCall h xs,c⟩) ∧
      trace t (code q ⟨.takeCall h xs,c⟩) = traceAt b (ptr s) (frame s) (arg s) (dst s) (receipt s) q ⟨.takeCall h xs,c⟩ ∧
      (∀ o ∈ traceAt b (ptr s) (frame s) (arg s) (dst s) (receipt s) q ⟨.takeCall h xs,c⟩, permits r o) ∧
      y.mem = (write (write (write (write (write t.mem (frame s+word 64) h.heap.offset) (frame s+word 72) (amount q c h)) (frame s+word 80) (word q.slot)) (frame s+word 88) (word (take q c h).shift)) (link s) (resume b (⟨.takeCall h xs,c⟩ : Edge).op)) ∧
      kept s y ∧ registers s q y (Edge.dst q ⟨.takeCall h xs,c⟩) ∧
      Args (instanceAt b s q ⟨.takeCall h xs,c⟩ (Job.consume (payload q c h) (take q c h))) y ∧ packed (instanceAt b s q ⟨.takeCall h xs,c⟩ (Job.consume (payload q c h) (take q c h))) (read y.mem) (buffers s).args := by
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
      conn,stream,pos,limit,addr,state,flags,wire,pc,sp,live,k1,k2,k3,k4,k5,im,testOk,difference,roomNat,canCall,linkW,headAt,perm88,shiftEq,lenRead,ext,grant0,old64x0,old64x8,old64x16,old64x24,set64,image0,grant1,old72x0,old72x8,old72x16,old72x24,skip72x64,set72,image1,grant2,old80x0,old80x8,old80x16,old80x24,skip80x64,skip80x72,set80,image2,grant3,old88x0,old88x8,old88x16,old88x24,skip88x64,skip88x72,skip88x80,set88,image3,link0,link8,link16,link24,link64,link72,link80,link88,retAt]
  obtain ⟨loc,tr,perm,mem,ctrl⟩ := check y rfl
  have run : Segment r b t (traceAt b (ptr s) (frame s) (arg s) (dst s) (receipt s) q ⟨.takeCall h xs,c⟩) y := by
    rw [← tr]
    exact loc.run e.code (tr.symm ▸ perm)
  obtain ⟨keptY,regsY,argsY,packY⟩ := ctrl
  have stableY : Stable (rest s q) (spills s) y.mem := by rw [mem]; exact stableLink
  have agreeY : Agree (scratch s) (beforeCall s q rs ⟨.takeCall h xs,c⟩) y.mem := by
    rw [mem,modelCall]
    exact (((((agree.localStore (privateOf (stackStore s 64 (by decide))) h.heap.offset).localStore (privateOf (stackStore s 72 (by decide))) (amount q c h)).localStore (privateOf (stackStore s 80 (by decide))) (word q.slot)).localStore (privateOf (stackStore s 88 (by decide))) (word (take q c h).shift)).localStore (privateOf (fun a l => Or.inr (linkNested s a l))) (resume b (⟨.takeCall h xs,c⟩ : Edge).op))
  obtain ⟨u,child,next⟩ := continueCall e path ok (j:=(Job.consume (payload q c h) (take q c h))) rfl stableY keptY regsY argsY packY (by intro eq; cases eq) agreeY
  exact ⟨u,⟨y,run,child⟩,next⟩

end Libp2p.MplexEmit.X86_64
