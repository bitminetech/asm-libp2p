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

@[local simp] private theorem fx50 (back : Val → Cpu → Cpu) (s : Cpu) :
    effectWith back 50 s = load s .rax (s.regs.rbp+88) 4 := rfl
@[local simp] private theorem fx51 (back : Val → Cpu → Cpu) (s : Cpu) :
    effectWith back 51 s = (s.setFlags (Flags.sub .q s.regs.rax (-1) s.flags)).setRip (s.rip+4) := rfl
@[local simp] private theorem fx52 (back : Val → Cpu → Cpu) (s : Cpu) :
    effectWith back 52 s = if Cc.eval .e s.flags then s.setRipChecked (s.rip+2+(62)) else s.setRip (s.rip+2) := rfl
@[local simp] private theorem fx53 (back : Val → Cpu → Cpu) (s : Cpu) :
    effectWith back 53 s = (s.setReg .q .rcx s.regs.r13).setRip (s.rip+3) := rfl
@[local simp] private theorem fx54 (back : Val → Cpu → Cpu) (s : Cpu) :
    effectWith back 54 s = ((s.setFlags (Flags.sub .q s.regs.rcx s.regs.r12 s.flags)).setReg .q .rcx (s.regs.rcx-s.regs.r12)).setRip (s.rip+3) := rfl
@[local simp] private theorem fx55 (back : Val → Cpu → Cpu) (s : Cpu) :
    effectWith back 55 s = (s.setFlags (Flags.sub .q s.regs.rcx 17 s.flags)).setRip (s.rip+4) := rfl
@[local simp] private theorem fx56 (back : Val → Cpu → Cpu) (s : Cpu) :
    effectWith back 56 s = if Cc.eval .b s.flags then s.setRipChecked (s.rip+6+(399)) else s.setRip (s.rip+6) := rfl
@[local simp] private theorem fx57 (back : Val → Cpu → Cpu) (s : Cpu) :
    effectWith back 57 s = ((s.setFlags (Flags.sub .q s.regs.rcx 16 s.flags)).setReg .q .rcx (s.regs.rcx-16)).setRip (s.rip+4) := rfl
@[local simp] private theorem fx58 (back : Val → Cpu → Cpu) (s : Cpu) :
    effectWith back 58 s = ((s.setFlags (Flags.add .q s.regs.rax s.regs.r15 s.flags)).setReg .q .rax (s.regs.rax+s.regs.r15)).setRip (s.rip+3) := rfl
@[local simp] private theorem fx59 (back : Val → Cpu → Cpu) (s : Cpu) :
    effectWith back 59 s = load s .rdx (s.regs.rax+8) 4 := rfl
@[local simp] private theorem fx60 (back : Val → Cpu → Cpu) (s : Cpu) :
    effectWith back 60 s = ((s.setFlags (Flags.sub .q s.regs.rdx (s.mem.readSize .q (s.regs.rax+16)) s.flags)).setReg .q .rdx (s.regs.rdx-(s.mem.readSize .q (s.regs.rax+16)))).setRip (s.rip+4) := rfl
@[local simp] private theorem fx61 (back : Val → Cpu → Cpu) (s : Cpu) :
    effectWith back 61 s = (s.setFlags (Flags.sub .q s.regs.rdx s.regs.rcx s.flags)).setRip (s.rip+3) := rfl
@[local simp] private theorem fx62 (back : Val → Cpu → Cpu) (s : Cpu) :
    effectWith back 62 s = (s.setReg .q .rdx (if Cc.eval .ae s.flags then s.regs.rcx else s.regs.rdx)).setRip (s.rip+4) := by
  simp only [effectWith,fin62]
  split <;> simp [Cpu.setReg,Regs.set]
@[local simp] private theorem fx63 (back : Val → Cpu → Cpu) (s : Cpu) :
    effectWith back 63 s = store s (s.regs.rsp+24) s.regs.rdx 5 := rfl
@[local simp] private theorem fx64 (back : Val → Cpu → Cpu) (s : Cpu) :
    effectWith back 64 s = load s .rax (s.regs.rsp) 4 := rfl
@[local simp] private theorem fx65 (back : Val → Cpu → Cpu) (s : Cpu) :
    effectWith back 65 s = ((s.undefBit.2.setFlags (Flags.logic .q (s.regs.rax &&& 1) s.undefBit.1 s.flags)).setReg .q .rax (s.regs.rax &&& 1)).setRip (s.rip+4) := rfl
@[local simp] private theorem fx66 (back : Val → Cpu → Cpu) (s : Cpu) :
    effectWith back 66 s = ((s.setFlags (Flags.add .q s.regs.rax 1 s.flags)).setReg .q .rax (s.regs.rax+1)).setRip (s.rip+4) := rfl
@[local simp] private theorem fx67 (back : Val → Cpu → Cpu) (s : Cpu) :
    effectWith back 67 s = store s (s.regs.rsp+16) s.regs.rax 5 := rfl
@[local simp] private theorem fx68 (back : Val → Cpu → Cpu) (s : Cpu) :
    effectWith back 68 s = s.setRipChecked (s.rip+2+(101)) := rfl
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

private def code (_q : Request) (_e : Edge) : List (Fin 166) := [63, 64, 65, 66, 67, 68, 90, 91, 92, 93, 94, 95, 96, 97, 98]

theorem step_writeCall (e : Boundary r b s q initial) (c : Cursor) (h : Chunk) (xs : List Chunk) :
    Progress r b s q initial ⟨.writeCall h xs,c⟩ := by
  intro rs path ok t inv
  obtain ⟨st,agree,control⟩ := inv
  obtain ⟨pc,sp,live,⟨k1,k2,k3,k4,k5⟩,⟨conn,stream,pos,limit,addr,state,flags,wire,ext⟩,ans⟩ := control
  have changeAll := allChanges st
  have im := loaded e changeAll
  have jump90 := e.branches 365 (by decide)
  have queue : c.queue = h::xs := ok.1
  have testOk : ¬c.room q < 17 := ok.2
  try simp [needsClose,bit] at testOk
  have valid : Ready q c := e.valid _ _ path
  have md : Metadata (read t.mem) (buffers s) q c := fields e path True.intro agree
  have headAt := md.head
  have perm88 := (e.stateRights _ (streamField valid 88 (by decide) (by decide)).2).1
  have headEq : c.head ≠ -1 := (headFacts valid queue).1.symm ▸ (headFacts valid queue).2.1
  have difference : dst s+q.skip+q.capacity - (dst s+c.pos q) = c.room q := by unfold Cursor.pos Cursor.room; bv_omega
  have stack := e.stack 0 (by decide)
  have roomNat : ¬(c.room q).toNat < 17 := ok.2
  have canCall := e.childCanonical (Job.header (writing q c h))
  have linkW := e.linkW
  have local8 := (e.stack 8 (by decide)).1
  have local16 := (e.stack 16 (by decide)).1
  have local24 := (e.stack 24 (by decide)).1
  have headData := (headFacts valid queue).1
  have fits := (headFacts valid queue).2.2
  have lengthAt := md.length h xs queue
  have sentAt := md.sent h xs queue
  have load0 := (e.stateRights _ fits.1.2).1
  have load1 := (e.stateRights _ fits.2.2).1
  have notEnd := (headFacts valid queue).2.1
  have heapOrder (v : Word) : h.heap.offset+(ptr s+v) = ptr s+(h.heap.offset+v) := by bv_omega
  have order := heapOrder 8
  have order2 := heapOrder 16
  have middle : ∃ v, Segment r b t (block b (ptr s) (frame s) (arg s) (dst s) (receipt s) q c 0 0 [50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62]) v ∧ v.mem = t.mem ∧
      v.rip = b+240 ∧ v.regs.rsp = frame s ∧ v.ms = none ∧ kept s v ∧
      registers s q v ⟨.loop,c⟩ ∧ v.regs.rdx = amount q c h := by
    let v := roll t ([50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62] : List (Fin 166))
    have test : ∀ v : Cpu, v = roll t ([50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62] : List (Fin 166)) →
      Located b t ([50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62] : List (Fin 166)) ∧
      trace t ([50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62] : List (Fin 166)) = block b (ptr s) (frame s) (arg s) (dst s) (receipt s) q c 0 0 [50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62] ∧
      (∀ o ∈ block b (ptr s) (frame s) (arg s) (dst s) (receipt s) q c 0 0 [50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62], permits r o) ∧
      v.mem = t.mem ∧ v.rip = b+240 ∧ v.regs.rsp = frame s ∧ v.ms = none ∧ kept s v ∧
      registers s q v ⟨.loop,c⟩ ∧ v.regs.rdx = amount q c h := by
      intro v hv
      simp [BitVec.lt_def,BitVec.le_def,word,ptr,dst,receipt,arg,buffers,Addresses.stream,Addresses.pos,Addresses.connection,location,
        Edge.src,Edge.dst,resume,BitVec.ofNat_add,BitVec.add_assoc,BitVec.sub_eq_add_neg,
        answer,current,opened,resetCursor,finCursor,afterWrite,Cursor.pos,Cursor.room,read,write,ret,link,Invocation.first,Invocation.second,Invocation.third,Addresses.body,instanceAt,context,target,mplex_headerBase,chunk_takeBase,take,payload,reset,closing,opening,writing,key,dataHeader,resetHeader,closeHeader,openHeader,side,bit,amount,BitVec.ofNat_toNat,BitVec.setWidth_eq] at conn stream pos limit addr state flags wire pc sp live k1 k2 k3 k4 k5 im jump90 testOk headAt perm88 headEq difference stack roomNat canCall linkW local8 local16 local24 lengthAt sentAt load0 load1 headData notEnd order order2
      simp (config := { implicitDefEqProofs := false }) [hv,code,event,block,traceAt,trace,Located,roll,Control,registers,kept,
        BitVec.lt_def,BitVec.le_def,word,ptr,dst,receipt,arg,buffers,Addresses.stream,Addresses.pos,Addresses.connection,location,
        Edge.src,Edge.dst,resume,BitVec.ofNat_add,BitVec.add_assoc,BitVec.sub_eq_add_neg,
        answer,current,opened,resetCursor,finCursor,afterWrite,Cursor.pos,Cursor.room,read,write,ret,link,
        effect,again,load,store,callEffect,permits,offsets,Cpu.setReg,Regs.set,Regs.get,
        Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,
        OnStreamClose.X86_64.logic_e,OnStreamClose.X86_64.logic_ne,OnStreamClose.X86_64.eqFlag,
        OnStreamClose.X86_64.neFlag,ShellSize.X86_64.trunc_quad,Handle.X86_64.shift,Slot.X86_64.advanced,
        OnStreamClose.X86_64.zero,Cpu.push,Cpu.writeMem,Cpu.getXmm,instructions,sites,Invocation.first,Invocation.second,Invocation.third,Addresses.body,instanceAt,context,target,mplex_headerBase,chunk_takeBase,take,payload,reset,closing,opening,writing,key,dataHeader,resetHeader,closeHeader,openHeader,side,bit,amount,BitVec.ofNat_toNat,BitVec.setWidth_eq,PeerEvict.X86_64.carry,Args,packed,removeBase,BitVec.ofNat_toNat,HeapFree.word,
        conn,stream,pos,limit,addr,state,flags,wire,pc,sp,live,k1,k2,k3,k4,k5,im,jump90,testOk,headAt,perm88,headEq,difference,stack,roomNat,canCall,linkW,local8,local16,local24,lengthAt,sentAt,load0,load1,headData,notEnd,order,order2,Nat.not_lt.mpr roomNat,OnStreamClose.X86_64.aeFlag]
      all_goals simp only [← Nat.not_lt,ite_not]
    obtain ⟨loc,tr,perm,mem,result⟩ := test v rfl
    refine ⟨v,?_,mem,result⟩
    rw [← tr]
    exact loc.run e.code (tr.symm ▸ perm)
  obtain ⟨v,lead,memV,pcV,spV,liveV,⟨a1,a2,a3,a4,a5⟩,⟨vconn,vstream,vpos,vlimit,vaddr,vstate,vflags,vwire,extV⟩,countV⟩ := middle
  have grant0 := (e.stack 24 (by decide)).2
  have old24x0 := stackOther s t.mem (dataHeader q c h).length 0 24 (by decide) (by decide) (by decide)
  have old24x8 := stackOther s t.mem (dataHeader q c h).length 8 24 (by decide) (by decide) (by decide)
  have old24x16 := stackOther s t.mem (dataHeader q c h).length 16 24 (by decide) (by decide) (by decide)
  have set24 := stored t.mem (frame s+word 24) (dataHeader q c h).length
  have stable0 : Stable (rest s q) (spills s) (write t.mem (frame s+word 24) (dataHeader q c h).length) := st.word (stackRest s q 24 (by decide) (by decide))
  have image0 := loaded e (allChanges stable0)
  have grant1 := (e.stack 16 (by decide)).2
  have old16x0 := stackOther s (write t.mem (frame s+word 24) (dataHeader q c h).length) (dataHeader q c h).kind 0 16 (by decide) (by decide) (by decide)
  have old16x8 := stackOther s (write t.mem (frame s+word 24) (dataHeader q c h).length) (dataHeader q c h).kind 8 16 (by decide) (by decide) (by decide)
  have old16x24 := stackOther s (write t.mem (frame s+word 24) (dataHeader q c h).length) (dataHeader q c h).kind 24 16 (by decide) (by decide) (by decide)
  have set16 := stored (write t.mem (frame s+word 24) (dataHeader q c h).length) (frame s+word 16) (dataHeader q c h).kind
  have stable1 : Stable (rest s q) (spills s) (write (write t.mem (frame s+word 24) (dataHeader q c h).length) (frame s+word 16) (dataHeader q c h).kind) := stable0.word (stackRest s q 16 (by decide) (by decide))
  have image1 := loaded e (allChanges stable1)
  have grant2 := (e.stack 64 (by decide)).2
  have old64x0 := stackOther s (write (write t.mem (frame s+word 24) (dataHeader q c h).length) (frame s+word 16) (dataHeader q c h).kind) (key q (dataHeader q c h)) 0 64 (by decide) (by decide) (by decide)
  have old64x8 := stackOther s (write (write t.mem (frame s+word 24) (dataHeader q c h).length) (frame s+word 16) (dataHeader q c h).kind) (key q (dataHeader q c h)) 8 64 (by decide) (by decide) (by decide)
  have old64x16 := stackOther s (write (write t.mem (frame s+word 24) (dataHeader q c h).length) (frame s+word 16) (dataHeader q c h).kind) (key q (dataHeader q c h)) 16 64 (by decide) (by decide) (by decide)
  have old64x24 := stackOther s (write (write t.mem (frame s+word 24) (dataHeader q c h).length) (frame s+word 16) (dataHeader q c h).kind) (key q (dataHeader q c h)) 24 64 (by decide) (by decide) (by decide)
  have set64 := stored (write (write t.mem (frame s+word 24) (dataHeader q c h).length) (frame s+word 16) (dataHeader q c h).kind) (frame s+word 64) (key q (dataHeader q c h))
  have stable2 : Stable (rest s q) (spills s) (write (write (write t.mem (frame s+word 24) (dataHeader q c h).length) (frame s+word 16) (dataHeader q c h).kind) (frame s+word 64) (key q (dataHeader q c h))) := stable1.word (stackRest s q 64 (by decide) (by decide))
  have image2 := loaded e (allChanges stable2)
  have grant3 := (e.stack 72 (by decide)).2
  have old72x0 := stackOther s (write (write (write t.mem (frame s+word 24) (dataHeader q c h).length) (frame s+word 16) (dataHeader q c h).kind) (frame s+word 64) (key q (dataHeader q c h))) (dataHeader q c h).length 0 72 (by decide) (by decide) (by decide)
  have old72x8 := stackOther s (write (write (write t.mem (frame s+word 24) (dataHeader q c h).length) (frame s+word 16) (dataHeader q c h).kind) (frame s+word 64) (key q (dataHeader q c h))) (dataHeader q c h).length 8 72 (by decide) (by decide) (by decide)
  have old72x16 := stackOther s (write (write (write t.mem (frame s+word 24) (dataHeader q c h).length) (frame s+word 16) (dataHeader q c h).kind) (frame s+word 64) (key q (dataHeader q c h))) (dataHeader q c h).length 16 72 (by decide) (by decide) (by decide)
  have old72x24 := stackOther s (write (write (write t.mem (frame s+word 24) (dataHeader q c h).length) (frame s+word 16) (dataHeader q c h).kind) (frame s+word 64) (key q (dataHeader q c h))) (dataHeader q c h).length 24 72 (by decide) (by decide) (by decide)
  have skip72x64 := stackOther s (write (write (write t.mem (frame s+word 24) (dataHeader q c h).length) (frame s+word 16) (dataHeader q c h).kind) (frame s+word 64) (key q (dataHeader q c h))) (dataHeader q c h).length 64 72 (by decide) (by decide) (by decide)
  have set72 := stored (write (write (write t.mem (frame s+word 24) (dataHeader q c h).length) (frame s+word 16) (dataHeader q c h).kind) (frame s+word 64) (key q (dataHeader q c h))) (frame s+word 72) (dataHeader q c h).length
  have stable3 : Stable (rest s q) (spills s) (write (write (write (write t.mem (frame s+word 24) (dataHeader q c h).length) (frame s+word 16) (dataHeader q c h).kind) (frame s+word 64) (key q (dataHeader q c h))) (frame s+word 72) (dataHeader q c h).length) := stable2.word (stackRest s q 72 (by decide) (by decide))
  have image3 := loaded e (allChanges stable3)
  have link0 := linkSkip s (write (write (write (write t.mem (frame s+word 24) (dataHeader q c h).length) (frame s+word 16) (dataHeader q c h).kind) (frame s+word 64) (key q (dataHeader q c h))) (frame s+word 72) (dataHeader q c h).length) (resume b (⟨.writeCall h xs,c⟩ : Edge).op) 0 (by decide)
  have link8 := linkSkip s (write (write (write (write t.mem (frame s+word 24) (dataHeader q c h).length) (frame s+word 16) (dataHeader q c h).kind) (frame s+word 64) (key q (dataHeader q c h))) (frame s+word 72) (dataHeader q c h).length) (resume b (⟨.writeCall h xs,c⟩ : Edge).op) 8 (by decide)
  have link16 := linkSkip s (write (write (write (write t.mem (frame s+word 24) (dataHeader q c h).length) (frame s+word 16) (dataHeader q c h).kind) (frame s+word 64) (key q (dataHeader q c h))) (frame s+word 72) (dataHeader q c h).length) (resume b (⟨.writeCall h xs,c⟩ : Edge).op) 16 (by decide)
  have link24 := linkSkip s (write (write (write (write t.mem (frame s+word 24) (dataHeader q c h).length) (frame s+word 16) (dataHeader q c h).kind) (frame s+word 64) (key q (dataHeader q c h))) (frame s+word 72) (dataHeader q c h).length) (resume b (⟨.writeCall h xs,c⟩ : Edge).op) 24 (by decide)
  have link64 := linkSkip s (write (write (write (write t.mem (frame s+word 24) (dataHeader q c h).length) (frame s+word 16) (dataHeader q c h).kind) (frame s+word 64) (key q (dataHeader q c h))) (frame s+word 72) (dataHeader q c h).length) (resume b (⟨.writeCall h xs,c⟩ : Edge).op) 64 (by decide)
  have link72 := linkSkip s (write (write (write (write t.mem (frame s+word 24) (dataHeader q c h).length) (frame s+word 16) (dataHeader q c h).kind) (frame s+word 64) (key q (dataHeader q c h))) (frame s+word 72) (dataHeader q c h).length) (resume b (⟨.writeCall h xs,c⟩ : Edge).op) 72 (by decide)
  have retAt := stored (write (write (write (write t.mem (frame s+word 24) (dataHeader q c h).length) (frame s+word 16) (dataHeader q c h).kind) (frame s+word 64) (key q (dataHeader q c h))) (frame s+word 72) (dataHeader q c h).length) (link s) (resume b (⟨.writeCall h xs,c⟩ : Edge).op)
  have stableLink : Stable (rest s q) (spills s) (write (write (write (write (write t.mem (frame s+word 24) (dataHeader q c h).length) (frame s+word 16) (dataHeader q c h).kind) (frame s+word 64) (key q (dataHeader q c h))) (frame s+word 72) (dataHeader q c h).length) (link s) (resume b (⟨.writeCall h xs,c⟩ : Edge).op)) := stable3.word (fun a l => Or.inr (Or.inl (linkNested s a l)))
  simp [BitVec.lt_def,BitVec.le_def,word,ptr,dst,receipt,arg,buffers,Addresses.stream,Addresses.pos,Addresses.connection,location,
      Edge.src,Edge.dst,resume,BitVec.ofNat_add,BitVec.add_assoc,BitVec.sub_eq_add_neg,
      answer,current,opened,resetCursor,finCursor,afterWrite,Cursor.pos,Cursor.room,read,write,ret,link,Invocation.first,Invocation.second,Invocation.third,Addresses.body,instanceAt,context,target,mplex_headerBase,chunk_takeBase,take,payload,reset,closing,opening,writing,key,dataHeader,resetHeader,closeHeader,openHeader,side,bit,BitVec.ofNat_toNat,BitVec.setWidth_eq] at memV pcV spV liveV a1 a2 a3 a4 a5 vconn vstream vpos vlimit vaddr vstate vflags vwire countV conn stream pos limit addr state flags wire pc sp live k1 k2 k3 k4 k5 im jump90 testOk headAt perm88 headEq difference stack roomNat canCall linkW local8 local16 local24 lengthAt sentAt load0 load1 headData notEnd order order2 grant0 old24x0 old24x8 old24x16 set24 image0 grant1 old16x0 old16x8 old16x24 set16 image1 grant2 old64x0 old64x8 old64x16 old64x24 set64 image2 grant3 old72x0 old72x8 old72x16 old72x24 skip72x64 set72 image3 link0 link8 link16 link24 link64 link72 retAt
  let y := roll v (code q ⟨.writeCall h xs,c⟩)
  have check : ∀ y : Cpu, y = roll v (code q ⟨.writeCall h xs,c⟩) →
      Located b v (code q ⟨.writeCall h xs,c⟩) ∧
      trace v (code q ⟨.writeCall h xs,c⟩) = block b (ptr s) (frame s) (arg s) (dst s) (receipt s) q c 0 0 [63, 64, 65, 66, 67, 68, 90, 91, 92, 93, 94, 95, 96, 97, 98] ∧
      (∀ o ∈ block b (ptr s) (frame s) (arg s) (dst s) (receipt s) q c 0 0 [63, 64, 65, 66, 67, 68, 90, 91, 92, 93, 94, 95, 96, 97, 98], permits r o) ∧
      y.mem = (write (write (write (write (write t.mem (frame s+word 24) (dataHeader q c h).length) (frame s+word 16) (dataHeader q c h).kind) (frame s+word 64) (key q (dataHeader q c h))) (frame s+word 72) (dataHeader q c h).length) (link s) (resume b (⟨.writeCall h xs,c⟩ : Edge).op)) ∧
      kept s y ∧ registers s q y (Edge.dst q ⟨.writeCall h xs,c⟩) ∧
      Args (instanceAt b s q ⟨.writeCall h xs,c⟩ (Job.header (writing q c h))) y ∧ packed (instanceAt b s q ⟨.writeCall h xs,c⟩ (Job.header (writing q c h))) (read y.mem) (buffers s).args := by
    intro y hy
    simp (config := { implicitDefEqProofs := false }) [hy,code,event,block,traceAt,trace,Located,roll,Control,registers,kept,
      BitVec.lt_def,BitVec.le_def,word,ptr,dst,receipt,arg,buffers,Addresses.stream,Addresses.pos,Addresses.connection,location,
      Edge.src,Edge.dst,resume,BitVec.ofNat_add,BitVec.add_assoc,BitVec.sub_eq_add_neg,
      answer,current,opened,resetCursor,finCursor,afterWrite,Cursor.pos,Cursor.room,read,write,ret,link,
      effect,again,load,store,callEffect,permits,offsets,Cpu.setReg,Regs.set,Regs.get,
      Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,
      OnStreamClose.X86_64.logic_e,OnStreamClose.X86_64.logic_ne,OnStreamClose.X86_64.eqFlag,
      OnStreamClose.X86_64.neFlag,ShellSize.X86_64.trunc_quad,Handle.X86_64.shift,Slot.X86_64.advanced,
      OnStreamClose.X86_64.zero,Cpu.push,Cpu.writeMem,Cpu.getXmm,instructions,sites,Invocation.first,Invocation.second,Invocation.third,Addresses.body,instanceAt,context,target,mplex_headerBase,chunk_takeBase,take,payload,reset,closing,opening,writing,key,dataHeader,resetHeader,closeHeader,openHeader,side,bit,BitVec.ofNat_toNat,BitVec.setWidth_eq,PeerEvict.X86_64.carry,Args,packed,removeBase,BitVec.ofNat_toNat,HeapFree.word,OnStreamClose.X86_64.aeFlag,
      memV,pcV,spV,liveV,a1,a2,a3,a4,a5,vconn,vstream,vpos,vlimit,vaddr,vstate,vflags,vwire,countV,conn,stream,pos,limit,addr,state,flags,wire,pc,sp,live,k1,k2,k3,k4,k5,im,jump90,testOk,headAt,perm88,headEq,difference,stack,roomNat,canCall,linkW,local8,local16,local24,lengthAt,sentAt,load0,load1,headData,notEnd,order,order2,grant0,old24x0,old24x8,old24x16,set24,image0,grant1,old16x0,old16x8,old16x24,set16,image1,grant2,old64x0,old64x8,old64x16,old64x24,set64,image2,grant3,old72x0,old72x8,old72x16,old72x24,skip72x64,set72,image3,link0,link8,link16,link24,link64,link72,retAt]
  obtain ⟨loc,tr,perm,mem,ctrl⟩ := check y rfl
  have run : Segment r b v (block b (ptr s) (frame s) (arg s) (dst s) (receipt s) q c 0 0 [63, 64, 65, 66, 67, 68, 90, 91, 92, 93, 94, 95, 96, 97, 98]) y := by
    rw [← tr]
    exact loc.run e.code (tr.symm ▸ perm)
  obtain ⟨keptY,regsY,argsY,packY⟩ := ctrl
  have stableY : Stable (rest s q) (spills s) y.mem := by rw [mem]; exact stableLink
  have agreeY : Agree (scratch s) (beforeCall s q rs ⟨.writeCall h xs,c⟩) y.mem := by
    rw [mem,modelCall]
    exact (((((agree.localStore (privateOf (stackStore s 24 (by decide))) (dataHeader q c h).length).localStore (privateOf (stackStore s 16 (by decide))) (dataHeader q c h).kind).localStore (privateOf (stackStore s 64 (by decide))) (key q (dataHeader q c h))).localStore (privateOf (stackStore s 72 (by decide))) (dataHeader q c h).length).localStore (privateOf (fun a l => Or.inr (linkNested s a l))) (resume b (⟨.writeCall h xs,c⟩ : Edge).op))
  obtain ⟨u,child,next⟩ := continueCall e path ok (j:=(Job.header (writing q c h))) rfl stableY keptY regsY argsY packY (by intro eq; cases eq) agreeY
  exact ⟨u,⟨y,lead.append run,child⟩,next⟩

end Libp2p.MplexEmit.X86_64
