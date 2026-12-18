import Proofs.OnStreamCloseX86_64Ready
import Proofs.PeerEvictX86_64Setup
import Proofs.MplexEmitX86_64StartOpen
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

@[local simp] private theorem fx48 (back : Val → Cpu → Cpu) (s : Cpu) :
    effectWith back 48 s = store s (s.regs.rsp+24) s.regs.r8 5 := rfl
@[local simp] private theorem fx49 (back : Val → Cpu → Cpu) (s : Cpu) :
    effectWith back 49 s = s.setRipChecked (s.rip+5+(173)) := rfl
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

private def code (_q : Request) (_e : Edge) : List (Fin 166) := [48, 49, 90, 91, 92, 93, 94, 95, 96, 97, 98]

private theorem keepDigit (s : Cpu) (m : Mem) (v : Word) (k j : Nat)
    (range : k+8 ≤ 32 ∨ 52 ≤ k) (hi : k+8 ≤ 208) (hj : j < 20) :
    Mem.read (write m (frame s+word k) v) (frame s+32+word j) = Mem.read m (frame s+32+word j) := by
  have st : Stable (Region (frame s+word k) 8) m (write m (frame s+word k) v) :=
    (self _ _).word (fun _ h => h)
  apply st
  rintro ⟨l,hl,eq⟩
  simp only [BitVec.add_assoc,BitVec.add_right_inj] at eq
  have := congrArg BitVec.toNat eq
  simp only [word,BitVec.toNat_add,BitVec.toNat_ofNat,show (32 : Word).toNat = 32 by rfl] at this
  omega

private theorem keepLinkDigit (s : Cpu) (m : Mem) (v : Word) (j : Nat) (hj : j < 20) :
    Mem.read (write m (link s) v) (frame s+32+word j) = Mem.read m (frame s+32+word j) := by
  apply privateOf (linkNested s) m v
  rintro ⟨l,hl,eq⟩
  simp only [word,BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.add_right_inj] at eq
  have := congrArg BitVec.toNat eq
  simp only [BitVec.toNat_add,BitVec.toNat_ofNat,show (32 : Word).toNat = 32 by rfl,
    show (-(88 : Word)).toNat = 2^64-88 by decide] at this
  omega

theorem step_openCall (e : Boundary r b s q initial) (c : Cursor) :
    Progress r b s q initial ⟨.openCall,c⟩ := by
  intro rs path ok t0 inv
  obtain ⟨v,first,start⟩ := startOpen e c ok inv
  obtain ⟨t,loop,⟨st,agree,digitsAt,flags,wire,kind⟩,names⟩ := makeName e c _ start
  obtain ⟨pc,⟨sp,live,⟨k1,k2,k3,k4,k5⟩,conn,stream,limit,addr,state⟩,pos,len,val,ten⟩ := digitsAt
  have changeAll := allChanges st
  have im := loaded e changeAll
  have jump90 := e.branches 365 (by decide)
  have canCall := e.childCanonical (Job.header (opening q c))
  have linkW := e.linkW
  have local8 := (e.stack 8 (by decide)).1
  have local16 := (e.stack 16 (by decide)).1
  have local24 := (e.stack 24 (by decide)).1
  have grant0 := (e.stack 24 (by decide)).2
  have old24x0 := stackOther s t.mem (openHeader q).length 0 24 (by decide) (by decide) (by decide)
  have old24x8 := stackOther s t.mem (openHeader q).length 8 24 (by decide) (by decide) (by decide)
  have old24x16 := stackOther s t.mem (openHeader q).length 16 24 (by decide) (by decide) (by decide)
  have set24 := stored t.mem (frame s+word 24) (openHeader q).length
  have stable0 : Stable (rest s q) (spills s) (write t.mem (frame s+word 24) (openHeader q).length) := st.word (stackRest s q 24 (by decide) (by decide))
  have image0 := loaded e (allChanges stable0)
  have grant1 := (e.stack 64 (by decide)).2
  have old64x0 := stackOther s (write t.mem (frame s+word 24) (openHeader q).length) (key q (openHeader q)) 0 64 (by decide) (by decide) (by decide)
  have old64x8 := stackOther s (write t.mem (frame s+word 24) (openHeader q).length) (key q (openHeader q)) 8 64 (by decide) (by decide) (by decide)
  have old64x16 := stackOther s (write t.mem (frame s+word 24) (openHeader q).length) (key q (openHeader q)) 16 64 (by decide) (by decide) (by decide)
  have old64x24 := stackOther s (write t.mem (frame s+word 24) (openHeader q).length) (key q (openHeader q)) 24 64 (by decide) (by decide) (by decide)
  have set64 := stored (write t.mem (frame s+word 24) (openHeader q).length) (frame s+word 64) (key q (openHeader q))
  have stable1 : Stable (rest s q) (spills s) (write (write t.mem (frame s+word 24) (openHeader q).length) (frame s+word 64) (key q (openHeader q))) := stable0.word (stackRest s q 64 (by decide) (by decide))
  have image1 := loaded e (allChanges stable1)
  have grant2 := (e.stack 72 (by decide)).2
  have old72x0 := stackOther s (write (write t.mem (frame s+word 24) (openHeader q).length) (frame s+word 64) (key q (openHeader q))) (openHeader q).length 0 72 (by decide) (by decide) (by decide)
  have old72x8 := stackOther s (write (write t.mem (frame s+word 24) (openHeader q).length) (frame s+word 64) (key q (openHeader q))) (openHeader q).length 8 72 (by decide) (by decide) (by decide)
  have old72x16 := stackOther s (write (write t.mem (frame s+word 24) (openHeader q).length) (frame s+word 64) (key q (openHeader q))) (openHeader q).length 16 72 (by decide) (by decide) (by decide)
  have old72x24 := stackOther s (write (write t.mem (frame s+word 24) (openHeader q).length) (frame s+word 64) (key q (openHeader q))) (openHeader q).length 24 72 (by decide) (by decide) (by decide)
  have skip72x64 := stackOther s (write (write t.mem (frame s+word 24) (openHeader q).length) (frame s+word 64) (key q (openHeader q))) (openHeader q).length 64 72 (by decide) (by decide) (by decide)
  have set72 := stored (write (write t.mem (frame s+word 24) (openHeader q).length) (frame s+word 64) (key q (openHeader q))) (frame s+word 72) (openHeader q).length
  have stable2 : Stable (rest s q) (spills s) (write (write (write t.mem (frame s+word 24) (openHeader q).length) (frame s+word 64) (key q (openHeader q))) (frame s+word 72) (openHeader q).length) := stable1.word (stackRest s q 72 (by decide) (by decide))
  have image2 := loaded e (allChanges stable2)
  have link0 := linkSkip s (write (write (write t.mem (frame s+word 24) (openHeader q).length) (frame s+word 64) (key q (openHeader q))) (frame s+word 72) (openHeader q).length) (resume b (⟨.openCall,c⟩ : Edge).op) 0 (by decide)
  have link8 := linkSkip s (write (write (write t.mem (frame s+word 24) (openHeader q).length) (frame s+word 64) (key q (openHeader q))) (frame s+word 72) (openHeader q).length) (resume b (⟨.openCall,c⟩ : Edge).op) 8 (by decide)
  have link16 := linkSkip s (write (write (write t.mem (frame s+word 24) (openHeader q).length) (frame s+word 64) (key q (openHeader q))) (frame s+word 72) (openHeader q).length) (resume b (⟨.openCall,c⟩ : Edge).op) 16 (by decide)
  have link24 := linkSkip s (write (write (write t.mem (frame s+word 24) (openHeader q).length) (frame s+word 64) (key q (openHeader q))) (frame s+word 72) (openHeader q).length) (resume b (⟨.openCall,c⟩ : Edge).op) 24 (by decide)
  have link64 := linkSkip s (write (write (write t.mem (frame s+word 24) (openHeader q).length) (frame s+word 64) (key q (openHeader q))) (frame s+word 72) (openHeader q).length) (resume b (⟨.openCall,c⟩ : Edge).op) 64 (by decide)
  have link72 := linkSkip s (write (write (write t.mem (frame s+word 24) (openHeader q).length) (frame s+word 64) (key q (openHeader q))) (frame s+word 72) (openHeader q).length) (resume b (⟨.openCall,c⟩ : Edge).op) 72 (by decide)
  have retAt := stored (write (write (write t.mem (frame s+word 24) (openHeader q).length) (frame s+word 64) (key q (openHeader q))) (frame s+word 72) (openHeader q).length) (link s) (resume b (⟨.openCall,c⟩ : Edge).op)
  have stableLink : Stable (rest s q) (spills s) (write (write (write (write t.mem (frame s+word 24) (openHeader q).length) (frame s+word 64) (key q (openHeader q))) (frame s+word 72) (openHeader q).length) (link s) (resume b (⟨.openCall,c⟩ : Edge).op)) := stable2.word (fun a l => Or.inr (Or.inl (linkNested s a l)))
  simp [BitVec.lt_def,BitVec.le_def,word,ptr,dst,receipt,arg,buffers,Addresses.stream,Addresses.pos,Addresses.connection,location,
      Edge.src,Edge.dst,resume,BitVec.ofNat_add,BitVec.add_assoc,BitVec.sub_eq_add_neg,
      answer,current,opened,resetCursor,finCursor,afterWrite,Cursor.pos,Cursor.room,read,write,ret,link,Invocation.first,Invocation.second,Invocation.third,Addresses.body,instanceAt,context,target,mplex_headerBase,chunk_takeBase,take,payload,reset,closing,opening,writing,key,dataHeader,resetHeader,closeHeader,openHeader,side,bit] at sp live k1 k2 k3 k4 k5 conn stream limit addr state pc im pos len val ten flags wire kind jump90 canCall linkW local8 local16 local24 grant0 old24x0 old24x8 old24x16 set24 image0 grant1 old64x0 old64x8 old64x16 old64x24 set64 image1 grant2 old72x0 old72x8 old72x16 old72x24 skip72x64 set72 image2 link0 link8 link16 link24 link64 link72 retAt
  let y := roll t (code q ⟨.openCall,c⟩)
  have check : ∀ y : Cpu, y = roll t (code q ⟨.openCall,c⟩) →
      Located b t (code q ⟨.openCall,c⟩) ∧
      trace t (code q ⟨.openCall,c⟩) = block b (ptr s) (frame s) (arg s) (dst s) (receipt s) q c 0 0 (code q ⟨.openCall,c⟩) ∧
      (∀ o ∈ block b (ptr s) (frame s) (arg s) (dst s) (receipt s) q c 0 0 (code q ⟨.openCall,c⟩), permits r o) ∧
      y.mem = (write (write (write (write t.mem (frame s+word 24) (openHeader q).length) (frame s+word 64) (key q (openHeader q))) (frame s+word 72) (openHeader q).length) (link s) (resume b (⟨.openCall,c⟩ : Edge).op)) ∧
      kept s y ∧ registers s q y (Edge.dst q ⟨.openCall,c⟩) ∧
      Args (instanceAt b s q ⟨.openCall,c⟩ (Job.header (opening q c))) y ∧ packed (instanceAt b s q ⟨.openCall,c⟩ (Job.header (opening q c))) (read y.mem) (buffers s).args := by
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
      sp,live,k1,k2,k3,k4,k5,conn,stream,limit,addr,state,pc,im,pos,len,val,ten,flags,wire,kind,jump90,canCall,linkW,local8,local16,local24,grant0,old24x0,old24x8,old24x16,set24,image0,grant1,old64x0,old64x8,old64x16,old64x24,set64,image1,grant2,old72x0,old72x8,old72x16,old72x24,skip72x64,set72,image2,link0,link8,link16,link24,link64,link72,retAt]
  obtain ⟨loc,tr,perm,mem,ctrl⟩ := check y rfl
  have run : Segment r b t (block b (ptr s) (frame s) (arg s) (dst s) (receipt s) q c 0 0 (code q ⟨.openCall,c⟩)) y := by
    rw [← tr]
    exact loc.run e.code (tr.symm ▸ perm)
  obtain ⟨keptY,regsY,argsY,packY⟩ := ctrl
  have stableY : Stable (rest s q) (spills s) y.mem := by rw [mem]; exact stableLink
  have agreeY : Agree (scratch s) (beforeCall s q rs ⟨.openCall,c⟩) y.mem := by
    rw [mem,modelCall]
    exact ((((agree.localStore (privateOf (stackStore s 24 (by decide))) (openHeader q).length).localStore (privateOf (stackStore s 64 (by decide))) (key q (openHeader q))).localStore (privateOf (stackStore s 72 (by decide))) (openHeader q).length).localStore (privateOf (fun a l => Or.inr (linkNested s a l))) (resume b (⟨.openCall,c⟩ : Edge).op))
  have namesY : named s q y := by
    intro j hj
    have bound : j < 20 := Nat.lt_of_lt_of_le hj (digitsBound q.id 20)
    rw [mem,keepLinkDigit s _ _ j bound,keepDigit s _ _ 72 j (by decide) (by decide) bound,keepDigit s _ _ 64 j (by decide) (by decide) bound,keepDigit s _ _ 24 j (by decide) (by decide) bound]
    exact names j hj
  obtain ⟨u,child,next⟩ := continueCall e path ok (j:=(Job.header (opening q c))) rfl stableY keptY regsY argsY packY (fun _ => namesY) agreeY
  exact ⟨u,⟨y,(first.append loop).append run,child⟩,next⟩

end Libp2p.MplexEmit.X86_64
