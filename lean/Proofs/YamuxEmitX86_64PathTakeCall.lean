import Proofs.OnStreamCloseX86_64Ready
import Proofs.PeerEvictX86_64Setup
import Proofs.YamuxEmitX86_64Words
namespace Libp2p.YamuxEmit.X86_64
open X86 hiding Region
open VarintPut.X86_64 (Region Observation)
open PeerRelease.X86_64 (Rights)


set_option maxRecDepth 18000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false
open PeerEvict.X86_64 (Stable readStored)
open StreamQueue.X86_64 (weaken self)

variable {r : Rights} {b : Word} {s t u : Cpu} {q : Request} {initial : Cursor}
  {m n : Mem} {rs : List Record} {z : Spot} {P : Word → Prop}

private theorem d2 : Value.trunc .d 2#64 = 2#64 := rfl
private theorem d8 : Value.trunc .d 8#64 = 8#64 := rfl

@[local simp] private theorem fx124 (back : Cpu → Cpu) (s : Cpu) :
    effectWith back 124 s = (s.setFlags (Flags.sub .q (s.mem.readSize .q (s.regs.rbp+88)) (-1) s.flags)).setRip (s.rip+5) := rfl
@[local simp] private theorem fx125 (back : Cpu → Cpu) (s : Cpu) :
    effectWith back 125 s = if Cc.eval .e s.flags then s.setRipChecked (s.rip+6+233) else s.setRip (s.rip+6) := rfl
@[local simp] private theorem fx126 (back : Cpu → Cpu) (s : Cpu) :
    effectWith back 126 s = load s .rax (s.regs.rbp+64) 4 := rfl
@[local simp] private theorem fx127 (back : Cpu → Cpu) (s : Cpu) :
    effectWith back 127 s = (s.undefBit.2.setFlags (Flags.logic .q s.regs.rax s.undefBit.1 s.flags)).setRip (s.rip+3) := rfl
@[local simp] private theorem fx128 (back : Cpu → Cpu) (s : Cpu) :
    effectWith back 128 s = if Cc.eval .e s.flags then s.setRipChecked (s.rip+6+392) else s.setRip (s.rip+6) := rfl
@[local simp] private theorem fx129 (back : Cpu → Cpu) (s : Cpu) :
    effectWith back 129 s = (s.setReg .q .rcx s.regs.r13).setRip (s.rip+3) := rfl
@[local simp] private theorem fx130 (back : Cpu → Cpu) (s : Cpu) :
    effectWith back 130 s = ((s.setFlags (Flags.sub .q s.regs.rcx s.regs.r12 s.flags)).setReg .q .rcx (s.regs.rcx-s.regs.r12)).setRip (s.rip+3) := rfl
@[local simp] private theorem fx131 (back : Cpu → Cpu) (s : Cpu) :
    effectWith back 131 s = (s.setFlags (Flags.sub .q s.regs.rcx 13 s.flags)).setRip (s.rip+4) := rfl
@[local simp] private theorem fx132 (back : Cpu → Cpu) (s : Cpu) :
    effectWith back 132 s = if Cc.eval .b s.flags then s.setRipChecked (s.rip+6+376) else s.setRip (s.rip+6) := rfl
@[local simp] private theorem fx133 (back : Cpu → Cpu) (s : Cpu) :
    effectWith back 133 s = ((s.setFlags (Flags.sub .q s.regs.rcx 12 s.flags)).setReg .q .rcx (s.regs.rcx-12)).setRip (s.rip+4) := rfl
@[local simp] private theorem fx134 (back : Cpu → Cpu) (s : Cpu) :
    effectWith back 134 s = (s.setReg .q .rdx s.regs.rax).setRip (s.rip+3) := rfl
@[local simp] private theorem fx135 (back : Cpu → Cpu) (s : Cpu) :
    effectWith back 135 s = (s.setFlags (Flags.sub .q s.regs.rdx s.regs.rcx s.flags)).setRip (s.rip+3) := rfl
@[local simp] private theorem fx136 (back : Cpu → Cpu) (s : Cpu) :
    effectWith back 136 s = (s.setReg .q .rdx (if Cc.eval .a s.flags then s.regs.rcx else s.regs.rdx)).setRip (s.rip+4) := by
  change (if Cc.eval .a s.flags then (s.setReg .q .rdx s.regs.rcx).setRip (s.rip+4) else s.setRip (s.rip+4)) = _
  split <;> simp [Cpu.setReg,Regs.set,Value.writeView,ShellSize.X86_64.trunc_quad,Cpu.setRip]
  all_goals rfl
@[local simp] private theorem fx137 (back : Cpu → Cpu) (s : Cpu) :
    effectWith back 137 s = (s.setReg .q .rdi s.regs.rbp).setRip (s.rip+3) := rfl
@[local simp] private theorem fx138 (back : Cpu → Cpu) (s : Cpu) :
    effectWith back 138 s = (s.setReg .q .rsi (s.regs.r12+12)).setRip (s.rip+5) := rfl
@[local simp] private theorem fx139 (back : Cpu → Cpu) (s : Cpu) :
    effectWith back 139 s = load s .rax (s.regs.rdi+88) 4 := rfl
@[local simp] private theorem fx140 (back : Cpu → Cpu) (s : Cpu) :
    effectWith back 140 s = ((s.setFlags (Flags.sub .q s.regs.rdi s.regs.r15 s.flags)).setReg .q .rdi (s.regs.rdi-s.regs.r15)).setRip (s.rip+3) := rfl
@[local simp] private theorem fx141 (back : Cpu → Cpu) (s : Cpu) :
    effectWith back 141 s = store s (s.regs.rsp+32) s.regs.rax 5 := rfl
@[local simp] private theorem fx142 (back : Cpu → Cpu) (s : Cpu) :
    effectWith back 142 s = store s (s.regs.rsp+40) s.regs.rdx 5 := rfl
@[local simp] private theorem fx143 (back : Cpu → Cpu) (s : Cpu) :
    effectWith back 143 s = store s (s.regs.rsp+48) s.regs.rdi 5 := rfl
@[local simp] private theorem fx144 (back : Cpu → Cpu) (s : Cpu) :
    effectWith back 144 s = (s.setReg .q .rdx s.regs.rsi).setRip (s.rip+3) := rfl
@[local simp] private theorem fx145 (back : Cpu → Cpu) (s : Cpu) :
    effectWith back 145 s = ((s.undefBit.2.setFlags (Flags.logic .q (s.regs.rsi &&& 7) s.undefBit.1 s.flags)).setReg .q .rsi (s.regs.rsi &&& 7)).setRip (s.rip+4) := rfl
@[local simp] private theorem fx146 (back : Cpu → Cpu) (s : Cpu) :
    effectWith back 146 s = store s (s.regs.rsp+56) s.regs.rsi 5 := rfl
@[local simp] private theorem fx147 (back : Cpu → Cpu) (s : Cpu) :
    effectWith back 147 s = ((s.undefBit.2.setFlags (Flags.logic .q (s.regs.rdx &&& (-8)) s.undefBit.1 s.flags)).setReg .q .rdx (s.regs.rdx &&& (-8))).setRip (s.rip+4) := rfl
@[local simp] private theorem fx148 (back : Cpu → Cpu) (s : Cpu) :
    effectWith back 148 s = (s.setReg .q .rdi s.regs.r15).setRip (s.rip+3) := rfl
@[local simp] private theorem fx149 (back : Cpu → Cpu) (s : Cpu) :
    effectWith back 149 s = (s.setReg .q .rsi (s.regs.rsp+32)).setRip (s.rip+5) := rfl
@[local simp] private theorem fx150 (back : Cpu → Cpu) (s : Cpu) :
    effectWith back 150 s = callEffect (-803) s := rfl

private theorem selectOffer (x y : Word) (f : Flags) :
    (if Cc.eval .a (Flags.sub .q x y f) then y else x) = (if x < y then x else y) := by
  rw [select,least]
  split <;> split <;> bv_omega

private theorem minSwap (x y : Word) :
    (if x < y then x else y) = (if y < x then y else x) := by
  split <;> split <;> bv_omega

private theorem unbase (a b : Word) : a + b - a = b := by bv_omega

theorem step_takeCall (e : Boundary r b s q initial) (c : Cursor) (h : Chunk) (xs : List Chunk) :
    Progress r b s q initial ⟨.takeCall h xs,c⟩ := by
  intro rs path ok t inv
  obtain ⟨st,agree,control⟩ := inv
  obtain ⟨pc,sp,live,⟨k1,k2,k3,k4,k5⟩,⟨conn,stream,pos,limit,addr,state,flags,wire,start,ext⟩,ans⟩ := control
  have changeAll := allChanges st
  have im := loaded e changeAll
  have queue : c.queue = h::xs := ok.1
  have testOk : c.credit ≠ 0 ∧ ¬c.room q < 13 := ok.2
  try simp [needsClose,bit] at testOk
  obtain ⟨ok1,ok2⟩ := testOk
  have valid : Ready q c := e.valid _ _ path
  have md : Metadata (read t.mem) (buffers s) q c := fields e path True.intro agree
  have headAt := md.head
  have perm88 := (e.stateRights _ (streamField valid 88 (by decide) (by decide)).2).1
  have creditAt := md.credit
  have perm64 := (e.stateRights _ (streamField valid 64 (by decide) (by decide)).2).1
  have headEq : c.head ≠ -1 := (headFacts valid queue).1.symm ▸ (headFacts valid queue).2.1
  have difference : dst s+q.skip+q.capacity - (dst s+c.pos q) = c.room q := by unfold Cursor.pos Cursor.room; bv_omega
  have roomNat : ¬(c.room q).toNat < 13 := ok.2.2
  have childBase : b-144#64 = b+18446744073709551472#64 := BitVec.sub_eq_add_neg _ _
  have canCall := e.childCanonical (Job.consume (c.pos q) (take q c h))
  have linkW := e.linkW
  have offered : (if c.room q-12 < c.credit then c.room q-12 else c.credit) = offer q c := by
    exact minSwap _ _
  have shiftEq : (dst s+c.pos q+12) &&& 7 = word (take q c h).shift :=
    bodyShift e.outputAlign
  have fieldHead : (take q c h).heap.offset = h.heap.offset := rfl
  have fieldSlot : (take q c h).slot = q.slot := rfl
  have fieldLimit : (take q c h).limit = offer q c := rfl
  have headPresent := (headFacts valid queue).2.1
  have headSet := (headFacts valid queue).1
  have grant0 := (e.stack 32 (by decide)).2
  have old32x0 := stackOther s t.mem h.heap.offset 0 32 (by decide) (by decide) (by decide)
  have old32x8 := stackOther s t.mem h.heap.offset 8 32 (by decide) (by decide) (by decide)
  have old32x16 := stackOther s t.mem h.heap.offset 16 32 (by decide) (by decide) (by decide)
  have old32x24 := stackOther s t.mem h.heap.offset 24 32 (by decide) (by decide) (by decide)
  have set32 := stored t.mem (frame s+word 32) h.heap.offset
  have stable0 : Stable (rest s q) (spills s) (write t.mem (frame s+word 32) h.heap.offset) := st.word (stackRest s q 32 (by decide) (by decide))
  have image0 := loaded e (allChanges stable0)
  have grant1 := (e.stack 40 (by decide)).2
  have old40x0 := stackOther s (write t.mem (frame s+word 32) h.heap.offset) (offer q c) 0 40 (by decide) (by decide) (by decide)
  have old40x8 := stackOther s (write t.mem (frame s+word 32) h.heap.offset) (offer q c) 8 40 (by decide) (by decide) (by decide)
  have old40x16 := stackOther s (write t.mem (frame s+word 32) h.heap.offset) (offer q c) 16 40 (by decide) (by decide) (by decide)
  have old40x24 := stackOther s (write t.mem (frame s+word 32) h.heap.offset) (offer q c) 24 40 (by decide) (by decide) (by decide)
  have skip40x32 := stackOther s (write t.mem (frame s+word 32) h.heap.offset) (offer q c) 32 40 (by decide) (by decide) (by decide)
  have set40 := stored (write t.mem (frame s+word 32) h.heap.offset) (frame s+word 40) (offer q c)
  have stable1 : Stable (rest s q) (spills s) (write (write t.mem (frame s+word 32) h.heap.offset) (frame s+word 40) (offer q c)) := stable0.word (stackRest s q 40 (by decide) (by decide))
  have image1 := loaded e (allChanges stable1)
  have grant2 := (e.stack 48 (by decide)).2
  have old48x0 := stackOther s (write (write t.mem (frame s+word 32) h.heap.offset) (frame s+word 40) (offer q c)) (word q.slot) 0 48 (by decide) (by decide) (by decide)
  have old48x8 := stackOther s (write (write t.mem (frame s+word 32) h.heap.offset) (frame s+word 40) (offer q c)) (word q.slot) 8 48 (by decide) (by decide) (by decide)
  have old48x16 := stackOther s (write (write t.mem (frame s+word 32) h.heap.offset) (frame s+word 40) (offer q c)) (word q.slot) 16 48 (by decide) (by decide) (by decide)
  have old48x24 := stackOther s (write (write t.mem (frame s+word 32) h.heap.offset) (frame s+word 40) (offer q c)) (word q.slot) 24 48 (by decide) (by decide) (by decide)
  have skip48x32 := stackOther s (write (write t.mem (frame s+word 32) h.heap.offset) (frame s+word 40) (offer q c)) (word q.slot) 32 48 (by decide) (by decide) (by decide)
  have skip48x40 := stackOther s (write (write t.mem (frame s+word 32) h.heap.offset) (frame s+word 40) (offer q c)) (word q.slot) 40 48 (by decide) (by decide) (by decide)
  have set48 := stored (write (write t.mem (frame s+word 32) h.heap.offset) (frame s+word 40) (offer q c)) (frame s+word 48) (word q.slot)
  have stable2 : Stable (rest s q) (spills s) (write (write (write t.mem (frame s+word 32) h.heap.offset) (frame s+word 40) (offer q c)) (frame s+word 48) (word q.slot)) := stable1.word (stackRest s q 48 (by decide) (by decide))
  have image2 := loaded e (allChanges stable2)
  have grant3 := (e.stack 56 (by decide)).2
  have old56x0 := stackOther s (write (write (write t.mem (frame s+word 32) h.heap.offset) (frame s+word 40) (offer q c)) (frame s+word 48) (word q.slot)) (word (take q c h).shift) 0 56 (by decide) (by decide) (by decide)
  have old56x8 := stackOther s (write (write (write t.mem (frame s+word 32) h.heap.offset) (frame s+word 40) (offer q c)) (frame s+word 48) (word q.slot)) (word (take q c h).shift) 8 56 (by decide) (by decide) (by decide)
  have old56x16 := stackOther s (write (write (write t.mem (frame s+word 32) h.heap.offset) (frame s+word 40) (offer q c)) (frame s+word 48) (word q.slot)) (word (take q c h).shift) 16 56 (by decide) (by decide) (by decide)
  have old56x24 := stackOther s (write (write (write t.mem (frame s+word 32) h.heap.offset) (frame s+word 40) (offer q c)) (frame s+word 48) (word q.slot)) (word (take q c h).shift) 24 56 (by decide) (by decide) (by decide)
  have skip56x32 := stackOther s (write (write (write t.mem (frame s+word 32) h.heap.offset) (frame s+word 40) (offer q c)) (frame s+word 48) (word q.slot)) (word (take q c h).shift) 32 56 (by decide) (by decide) (by decide)
  have skip56x40 := stackOther s (write (write (write t.mem (frame s+word 32) h.heap.offset) (frame s+word 40) (offer q c)) (frame s+word 48) (word q.slot)) (word (take q c h).shift) 40 56 (by decide) (by decide) (by decide)
  have skip56x48 := stackOther s (write (write (write t.mem (frame s+word 32) h.heap.offset) (frame s+word 40) (offer q c)) (frame s+word 48) (word q.slot)) (word (take q c h).shift) 48 56 (by decide) (by decide) (by decide)
  have set56 := stored (write (write (write t.mem (frame s+word 32) h.heap.offset) (frame s+word 40) (offer q c)) (frame s+word 48) (word q.slot)) (frame s+word 56) (word (take q c h).shift)
  have stable3 : Stable (rest s q) (spills s) (write (write (write (write t.mem (frame s+word 32) h.heap.offset) (frame s+word 40) (offer q c)) (frame s+word 48) (word q.slot)) (frame s+word 56) (word (take q c h).shift)) := stable2.word (stackRest s q 56 (by decide) (by decide))
  have image3 := loaded e (allChanges stable3)
  have link0 := linkSkip s (write (write (write (write t.mem (frame s+word 32) h.heap.offset) (frame s+word 40) (offer q c)) (frame s+word 48) (word q.slot)) (frame s+word 56) (word (take q c h).shift)) (resume b (⟨.takeCall h xs,c⟩ : Edge).op) 0 (by decide)
  have link8 := linkSkip s (write (write (write (write t.mem (frame s+word 32) h.heap.offset) (frame s+word 40) (offer q c)) (frame s+word 48) (word q.slot)) (frame s+word 56) (word (take q c h).shift)) (resume b (⟨.takeCall h xs,c⟩ : Edge).op) 8 (by decide)
  have link16 := linkSkip s (write (write (write (write t.mem (frame s+word 32) h.heap.offset) (frame s+word 40) (offer q c)) (frame s+word 48) (word q.slot)) (frame s+word 56) (word (take q c h).shift)) (resume b (⟨.takeCall h xs,c⟩ : Edge).op) 16 (by decide)
  have link24 := linkSkip s (write (write (write (write t.mem (frame s+word 32) h.heap.offset) (frame s+word 40) (offer q c)) (frame s+word 48) (word q.slot)) (frame s+word 56) (word (take q c h).shift)) (resume b (⟨.takeCall h xs,c⟩ : Edge).op) 24 (by decide)
  have link32 := linkSkip s (write (write (write (write t.mem (frame s+word 32) h.heap.offset) (frame s+word 40) (offer q c)) (frame s+word 48) (word q.slot)) (frame s+word 56) (word (take q c h).shift)) (resume b (⟨.takeCall h xs,c⟩ : Edge).op) 32 (by decide)
  have link40 := linkSkip s (write (write (write (write t.mem (frame s+word 32) h.heap.offset) (frame s+word 40) (offer q c)) (frame s+word 48) (word q.slot)) (frame s+word 56) (word (take q c h).shift)) (resume b (⟨.takeCall h xs,c⟩ : Edge).op) 40 (by decide)
  have link48 := linkSkip s (write (write (write (write t.mem (frame s+word 32) h.heap.offset) (frame s+word 40) (offer q c)) (frame s+word 48) (word q.slot)) (frame s+word 56) (word (take q c h).shift)) (resume b (⟨.takeCall h xs,c⟩ : Edge).op) 48 (by decide)
  have link56 := linkSkip s (write (write (write (write t.mem (frame s+word 32) h.heap.offset) (frame s+word 40) (offer q c)) (frame s+word 48) (word q.slot)) (frame s+word 56) (word (take q c h).shift)) (resume b (⟨.takeCall h xs,c⟩ : Edge).op) 56 (by decide)
  have retAt := stored (write (write (write (write t.mem (frame s+word 32) h.heap.offset) (frame s+word 40) (offer q c)) (frame s+word 48) (word q.slot)) (frame s+word 56) (word (take q c h).shift)) (link s) (resume b (⟨.takeCall h xs,c⟩ : Edge).op)
  have stableLink : Stable (rest s q) (spills s) (write (write (write (write (write t.mem (frame s+word 32) h.heap.offset) (frame s+word 40) (offer q c)) (frame s+word 48) (word q.slot)) (frame s+word 56) (word (take q c h).shift)) (link s) (resume b (⟨.takeCall h xs,c⟩ : Edge).op)) := stable3.word (fun a l => Or.inr (Or.inl (linkNested s a l)))
  simp [BitVec.lt_def,BitVec.le_def,word,ptr,dst,receipt,arg,buffers,Addresses.stream,Addresses.pos,Addresses.connection,location,
      Edge.src,Edge.dst,resume,BitVec.ofNat_add,BitVec.add_assoc,
      answer,opened,granted,resetCursor,finCursor,afterWrite,Cursor.pos,Cursor.room,read,write,ret,link,Invocation.first,Invocation.second,Invocation.third,Addresses.body,instanceAt,context,target,yamux_headerBase,chunk_takeBase,Record.header,opening,YamuxEmit.grant,writing,bit] at conn stream pos limit addr state flags wire start pc sp live k1 k2 k3 k4 k5 im ok1 ok2 headAt perm88 creditAt perm64 headEq difference roomNat canCall linkW offered shiftEq headPresent headSet grant0 old32x0 old32x8 old32x16 old32x24 set32 image0 grant1 old40x0 old40x8 old40x16 old40x24 skip40x32 set40 image1 grant2 old48x0 old48x8 old48x16 old48x24 skip48x32 skip48x40 set48 image2 grant3 old56x0 old56x8 old56x16 old56x24 skip56x32 skip56x40 skip56x48 set56 image3 link0 link8 link16 link24 link32 link40 link48 link56 retAt
  simp [BitVec.sub_eq_add_neg] at canCall
  let u := roll t ([124,125,126,127,128,129,130,131,132] : List (Fin 231))
  have checku : ∀ y : Cpu, y = roll t ([124,125,126,127,128,129,130,131,132] : List (Fin 231)) →
      Located b t ([124,125,126,127,128,129,130,131,132] : List (Fin 231)) ∧
      trace t ([124,125,126,127,128,129,130,131,132] : List (Fin 231)) = (([124,125,126,127,128,129,130,131,132] : List (Fin 231)).map (event b (ptr s) (frame s) (arg s) (dst s) (receipt s) q c)) ∧
      (∀ o ∈ (([124,125,126,127,128,129,130,131,132] : List (Fin 231)).map (event b (ptr s) (frame s) (arg s) (dst s) (receipt s) q c)), permits r o) ∧
      y.rip = b+586 ∧ y.regs.rsp = frame s ∧ y.ms = none ∧
      y.regs.rax = c.credit ∧ y.regs.rcx = c.room q ∧
      y.mem = t.mem ∧ kept s y ∧ registers s q y ⟨.loop,c⟩ := by
      intro y hy
      simp (config := { implicitDefEqProofs := false }) [hy,code,event,traceAt,trace,Located,roll,Control,registers,kept,
        BitVec.lt_def,BitVec.le_def,word,ptr,dst,receipt,arg,buffers,Addresses.stream,Addresses.pos,Addresses.connection,location,
        Edge.src,Edge.dst,resume,BitVec.ofNat_add,BitVec.add_assoc,
        answer,opened,granted,resetCursor,finCursor,afterWrite,Cursor.pos,Cursor.room,read,write,ret,link,
        effect,again,load,store,callEffect,permits,offsets,Cpu.setReg,Regs.set,Regs.get,
        Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,
        OnStreamClose.X86_64.logic_e,OnStreamClose.X86_64.logic_ne,OnStreamClose.X86_64.eqFlag,
        OnStreamClose.X86_64.neFlag,ShellSize.X86_64.trunc_quad,Handle.X86_64.shift,Slot.X86_64.advanced,
        OnStreamClose.X86_64.zero,Cpu.push,Cpu.writeMem,Cpu.getXmm,instructions,sites,Invocation.first,Invocation.second,Invocation.third,Addresses.body,instanceAt,context,target,yamux_headerBase,chunk_takeBase,Record.header,opening,YamuxEmit.grant,writing,bit,mask80,ne80,trunc80,d80,Args,packed,fieldHead,fieldSlot,fieldLimit,unbase,BitVec.ofNat_toNat,HeapFree.word,selectOffer,d2,d4,d8,
        conn,stream,pos,limit,addr,state,flags,wire,start,pc,sp,live,k1,k2,k3,k4,k5,im,ok1,Nat.not_lt_of_le roomNat,headAt,perm88,creditAt,perm64,headEq,difference]
  obtain ⟨loc0,tr0,perm0,info⟩ := checku u rfl
  have first : Segment r b t (([124,125,126,127,128,129,130,131,132] : List (Fin 231)).map (event b (ptr s) (frame s) (arg s) (dst s) (receipt s) q c)) u := by
    rw [← tr0]
    exact loc0.run e.code (tr0.symm ▸ perm0)
  have existsMid : ∃ v, Segment r b t (([124,125,126,127,128,129,130,131,132] : List (Fin 231)).map (event b (ptr s) (frame s) (arg s) (dst s) (receipt s) q c)) v ∧
      v.rip = b+586 ∧ v.regs.rsp = frame s ∧ v.ms = none ∧
      v.regs.rax = c.credit ∧ v.regs.rcx = c.room q ∧
      v.mem = t.mem ∧ kept s v ∧ registers s q v ⟨.loop,c⟩ := ⟨u,first,info⟩
  obtain ⟨v,lead,pcV,spV,liveV,creditV,roomV,memV,⟨s1,s2,s3,s4,s5⟩,⟨connV,streamV,posV,limitV,addrV,stateV,flagsV,wireV,startV,_⟩⟩ := existsMid
  simp [BitVec.lt_def,BitVec.le_def,word,ptr,dst,receipt,arg,buffers,Addresses.stream,Addresses.pos,Addresses.connection,location,
      Edge.src,Edge.dst,resume,BitVec.ofNat_add,BitVec.add_assoc,
      answer,opened,granted,resetCursor,finCursor,afterWrite,Cursor.pos,Cursor.room,read,write,ret,link] at pcV spV liveV creditV roomV memV s1 s2 s3 s4 s5 connV streamV posV limitV addrV stateV flagsV wireV startV
  let y := roll v ([133,134,135,136,137,138,139,140,141,142,143,144,145,146,147,148,149,150] : List (Fin 231))
  have checky : ∀ y : Cpu, y = roll v ([133,134,135,136,137,138,139,140,141,142,143,144,145,146,147,148,149,150] : List (Fin 231)) →
      Located b v ([133,134,135,136,137,138,139,140,141,142,143,144,145,146,147,148,149,150] : List (Fin 231)) ∧
      trace v ([133,134,135,136,137,138,139,140,141,142,143,144,145,146,147,148,149,150] : List (Fin 231)) = (([133,134,135,136,137,138,139,140,141,142,143,144,145,146,147,148,149,150] : List (Fin 231)).map (event b (ptr s) (frame s) (arg s) (dst s) (receipt s) q c)) ∧
      (∀ o ∈ (([133,134,135,136,137,138,139,140,141,142,143,144,145,146,147,148,149,150] : List (Fin 231)).map (event b (ptr s) (frame s) (arg s) (dst s) (receipt s) q c)), permits r o) ∧
      y.mem = (write (write (write (write (write t.mem (frame s+word 32) h.heap.offset) (frame s+word 40) (offer q c)) (frame s+word 48) (word q.slot)) (frame s+word 56) (word (take q c h).shift)) (link s) (resume b (⟨.takeCall h xs,c⟩ : Edge).op)) ∧
      kept s y ∧ registers s q y (Edge.dst q ⟨.takeCall h xs,c⟩) ∧
      Args (instanceAt b s q ⟨.takeCall h xs,c⟩ (Job.consume (c.pos q) (take q c h))) y ∧ packed (instanceAt b s q ⟨.takeCall h xs,c⟩ (Job.consume (c.pos q) (take q c h))) (read y.mem) (buffers s).args ∧
      (∀ r, (Job.consume (c.pos q) (take q c h)) = .header r → read y.mem ((buffers s).args+48) = ((buffers s).pos q c)) := by
      intro y hy
      simp (config := { implicitDefEqProofs := false }) [hy,childBase,pcV,spV,liveV,creditV,roomV,memV,s1,s2,s3,s4,s5,connV,streamV,posV,limitV,addrV,stateV,flagsV,wireV,startV,code,event,traceAt,trace,Located,roll,Control,registers,kept,
        BitVec.lt_def,BitVec.le_def,word,ptr,dst,receipt,arg,buffers,Addresses.stream,Addresses.pos,Addresses.connection,location,
        Edge.src,Edge.dst,resume,BitVec.ofNat_add,BitVec.add_assoc,
        answer,opened,granted,resetCursor,finCursor,afterWrite,Cursor.pos,Cursor.room,read,write,ret,link,
        effect,again,load,store,callEffect,permits,offsets,Cpu.setReg,Regs.set,Regs.get,
        Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,
        OnStreamClose.X86_64.logic_e,OnStreamClose.X86_64.logic_ne,OnStreamClose.X86_64.eqFlag,
        OnStreamClose.X86_64.neFlag,ShellSize.X86_64.trunc_quad,Handle.X86_64.shift,Slot.X86_64.advanced,
        OnStreamClose.X86_64.zero,Cpu.push,Cpu.writeMem,Cpu.getXmm,instructions,sites,Invocation.first,Invocation.second,Invocation.third,Addresses.body,instanceAt,context,target,yamux_headerBase,chunk_takeBase,Record.header,opening,YamuxEmit.grant,writing,bit,mask80,ne80,trunc80,d80,Args,packed,fieldHead,fieldSlot,fieldLimit,unbase,BitVec.ofNat_toNat,HeapFree.word,selectOffer,d2,d4,d8,
        conn,stream,pos,limit,addr,state,flags,wire,start,pc,sp,live,k1,k2,k3,k4,k5,im,ok1,ok2,headAt,perm88,creditAt,perm64,headEq,difference,Nat.not_lt_of_le roomNat,canCall,linkW,offered,shiftEq,headPresent,headSet,grant0,old32x0,old32x8,old32x16,old32x24,set32,image0,grant1,old40x0,old40x8,old40x16,old40x24,skip40x32,set40,image1,grant2,old48x0,old48x8,old48x16,old48x24,skip48x32,skip48x40,set48,image2,grant3,old56x0,old56x8,old56x16,old56x24,skip56x32,skip56x40,skip56x48,set56,image3,link0,link8,link16,link24,link32,link40,link48,link56,retAt]
  obtain ⟨loc,tr,perm,mem,ctrl⟩ := checky y rfl
  have run : Segment r b v (([133,134,135,136,137,138,139,140,141,142,143,144,145,146,147,148,149,150] : List (Fin 231)).map (event b (ptr s) (frame s) (arg s) (dst s) (receipt s) q c)) y := by
    rw [← tr]
    exact loc.run e.code (tr.symm ▸ perm)
  obtain ⟨keptY,regsY,argsY,packY,posY⟩ := ctrl
  have stableY : Stable (rest s q) (spills s) y.mem := by rw [mem]; exact stableLink
  have agreeY : Agree (scratch s) (beforeCall s q rs ⟨.takeCall h xs,c⟩) y.mem := by
    rw [mem,modelCall]
    exact (((((agree.localStore (privateOf (stackStore s 32 (by decide))) h.heap.offset).localStore (privateOf (stackStore s 40 (by decide))) (offer q c)).localStore (privateOf (stackStore s 48 (by decide))) (word q.slot)).localStore (privateOf (stackStore s 56 (by decide))) (word (take q c h).shift)).localStore (privateOf (fun a l => Or.inr (linkNested s a l))) (resume b (⟨.takeCall h xs,c⟩ : Edge).op))
  obtain ⟨u,child,next⟩ := continueCall e path ok (j:=(Job.consume (c.pos q) (take q c h))) rfl stableY keptY regsY argsY packY posY agreeY
  exact ⟨u,⟨y,lead.append run,child⟩,next⟩

end Libp2p.YamuxEmit.X86_64
