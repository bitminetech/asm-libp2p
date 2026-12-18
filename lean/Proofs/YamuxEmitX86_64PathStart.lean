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

@[local simp] private theorem fx0 (back : Cpu → Cpu) (s : Cpu) :
    effectWith back 0 s = (s.push .q s.regs.rbx).setRip (s.rip+1) := rfl
@[local simp] private theorem fx1 (back : Cpu → Cpu) (s : Cpu) :
    effectWith back 1 s = (s.push .q s.regs.rbp).setRip (s.rip+1) := rfl
@[local simp] private theorem fx2 (back : Cpu → Cpu) (s : Cpu) :
    effectWith back 2 s = (s.push .q s.regs.r12).setRip (s.rip+2) := rfl
@[local simp] private theorem fx3 (back : Cpu → Cpu) (s : Cpu) :
    effectWith back 3 s = (s.push .q s.regs.r13).setRip (s.rip+2) := rfl
@[local simp] private theorem fx4 (back : Cpu → Cpu) (s : Cpu) :
    effectWith back 4 s = (s.push .q s.regs.r14).setRip (s.rip+2) := rfl
@[local simp] private theorem fx5 (back : Cpu → Cpu) (s : Cpu) :
    effectWith back 5 s = (s.push .q s.regs.r15).setRip (s.rip+2) := rfl
@[local simp] private theorem fx6 (back : Cpu → Cpu) (s : Cpu) :
    effectWith back 6 s = ((s.setFlags (Flags.sub .q s.regs.rsp 104 s.flags)).setReg .q .rsp (s.regs.rsp-104)).setRip (s.rip+4) := rfl
@[local simp] private theorem fx7 (back : Cpu → Cpu) (s : Cpu) :
    effectWith back 7 s = (s.setReg .q .r15 s.regs.rdi).setRip (s.rip+3) := rfl
@[local simp] private theorem fx8 (back : Cpu → Cpu) (s : Cpu) :
    effectWith back 8 s = (s.setReg .q .r14 s.regs.rcx).setRip (s.rip+3) := rfl
@[local simp] private theorem fx9 (back : Cpu → Cpu) (s : Cpu) :
    effectWith back 9 s = load s .rbx (s.regs.rsi) 3 := rfl
@[local simp] private theorem fx10 (back : Cpu → Cpu) (s : Cpu) :
    effectWith back 10 s = load s .rbp (s.regs.rsi+8) 4 := rfl
@[local simp] private theorem fx11 (back : Cpu → Cpu) (s : Cpu) :
    effectWith back 11 s = ((s.setFlags (Flags.add .q s.regs.rbx s.regs.r15 s.flags)).setReg .q .rbx (s.regs.rbx+s.regs.r15)).setRip (s.rip+3) := rfl
@[local simp] private theorem fx12 (back : Cpu → Cpu) (s : Cpu) :
    effectWith back 12 s = ((s.setFlags (Flags.add .q s.regs.rbp s.regs.r15 s.flags)).setReg .q .rbp (s.regs.rbp+s.regs.r15)).setRip (s.rip+3) := rfl
@[local simp] private theorem fx13 (back : Cpu → Cpu) (s : Cpu) :
    effectWith back 13 s = load s .r12 (s.regs.rsi+16) 4 := rfl
@[local simp] private theorem fx14 (back : Cpu → Cpu) (s : Cpu) :
    effectWith back 14 s = ((s.setFlags (Flags.add .q s.regs.r12 s.regs.rdx s.flags)).setReg .q .r12 (s.regs.r12+s.regs.rdx)).setRip (s.rip+3) := rfl
@[local simp] private theorem fx15 (back : Cpu → Cpu) (s : Cpu) :
    effectWith back 15 s = store s (s.regs.rsp+24) s.regs.r12 5 := rfl
@[local simp] private theorem fx16 (back : Cpu → Cpu) (s : Cpu) :
    effectWith back 16 s = load s .r13 (s.regs.rsi+24) 4 := rfl
@[local simp] private theorem fx17 (back : Cpu → Cpu) (s : Cpu) :
    effectWith back 17 s = ((s.setFlags (Flags.add .q s.regs.r13 s.regs.r12 s.flags)).setReg .q .r13 (s.regs.r13+s.regs.r12)).setRip (s.rip+3) := rfl
@[local simp] private theorem fx18 (back : Cpu → Cpu) (s : Cpu) :
    effectWith back 18 s = load s .rax (s.regs.rbp+24) 4 := rfl
@[local simp] private theorem fx19 (back : Cpu → Cpu) (s : Cpu) :
    effectWith back 19 s = store s (s.regs.rsp) s.regs.rax 4 := rfl
@[local simp] private theorem fx20 (back : Cpu → Cpu) (s : Cpu) :
    effectWith back 20 s = load s .rax (s.regs.rbp+16) 4 := rfl
@[local simp] private theorem fx21 (back : Cpu → Cpu) (s : Cpu) :
    effectWith back 21 s = store s (s.regs.rsp+8) s.regs.rax 5 := rfl

private theorem saveFrame (e : Boundary r b s q initial) :
    ∃ t, Segment r b s (([0,1,2,3,4,5,6,7,8] : List (Fin 231)).map (event b (ptr s) (frame s) (arg s) (dst s) (receipt s) q initial)) t ∧
      t.mem = spills s ∧ kept s t ∧ t.rip = b+20 ∧ t.regs.rsp = frame s ∧ t.ms = none ∧
      t.regs.r15 = ptr s ∧ t.regs.rsi = arg s ∧ t.regs.rdx = dst s ∧ t.regs.r14 = receipt s := by
  have origin : s.regs.rsp = frame s+152 := by unfold frame; bv_omega
  have pc := e.entry
  have live := e.live
  have im := e.codeImage
  have grant0 := (e.stack 144 (by decide)).2
  have spilled0 : Stable (scratch s) s.mem (write s.mem (frame s+word 144) s.regs.rbx) := (self (scratch s) s.mem).word (stackStore s 144 (by decide))
  have image0 := loaded e (weaken spilled0 (fun _ h => .inl h))
  have grant1 := (e.stack 136 (by decide)).2
  have spilled1 : Stable (scratch s) s.mem (write (write s.mem (frame s+word 144) s.regs.rbx) (frame s+word 136) s.regs.rbp) := spilled0.word (stackStore s 136 (by decide))
  have image1 := loaded e (weaken spilled1 (fun _ h => .inl h))
  have grant2 := (e.stack 128 (by decide)).2
  have spilled2 : Stable (scratch s) s.mem (write (write (write s.mem (frame s+word 144) s.regs.rbx) (frame s+word 136) s.regs.rbp) (frame s+word 128) s.regs.r12) := spilled1.word (stackStore s 128 (by decide))
  have image2 := loaded e (weaken spilled2 (fun _ h => .inl h))
  have grant3 := (e.stack 120 (by decide)).2
  have spilled3 : Stable (scratch s) s.mem (write (write (write (write s.mem (frame s+word 144) s.regs.rbx) (frame s+word 136) s.regs.rbp) (frame s+word 128) s.regs.r12) (frame s+word 120) s.regs.r13) := spilled2.word (stackStore s 120 (by decide))
  have image3 := loaded e (weaken spilled3 (fun _ h => .inl h))
  have grant4 := (e.stack 112 (by decide)).2
  have spilled4 : Stable (scratch s) s.mem (write (write (write (write (write s.mem (frame s+word 144) s.regs.rbx) (frame s+word 136) s.regs.rbp) (frame s+word 128) s.regs.r12) (frame s+word 120) s.regs.r13) (frame s+word 112) s.regs.r14) := spilled3.word (stackStore s 112 (by decide))
  have image4 := loaded e (weaken spilled4 (fun _ h => .inl h))
  have grant5 := (e.stack 104 (by decide)).2
  have spilled5 : Stable (scratch s) s.mem (write (write (write (write (write (write s.mem (frame s+word 144) s.regs.rbx) (frame s+word 136) s.regs.rbp) (frame s+word 128) s.regs.r12) (frame s+word 120) s.regs.r13) (frame s+word 112) s.regs.r14) (frame s+word 104) s.regs.r15) := spilled4.word (stackStore s 104 (by decide))
  have image5 := loaded e (weaken spilled5 (fun _ h => .inl h))
  simp [word,write,BitVec.sub_eq_add_neg,BitVec.add_assoc] at grant0 image0 grant1 image1 grant2 image2 grant3 image3 grant4 image4 grant5 image5
  let u := roll s ([0,1,2,3,4,5,6,7,8] : List (Fin 231))
  have checkFrame : ∀ y : Cpu, y = roll s ([0,1,2,3,4,5,6,7,8] : List (Fin 231)) →
      Located b s ([0,1,2,3,4,5,6,7,8] : List (Fin 231)) ∧
      trace s ([0,1,2,3,4,5,6,7,8] : List (Fin 231)) = (([0,1,2,3,4,5,6,7,8] : List (Fin 231)).map (event b (ptr s) (frame s) (arg s) (dst s) (receipt s) q initial)) ∧
      (∀ o ∈ (([0,1,2,3,4,5,6,7,8] : List (Fin 231)).map (event b (ptr s) (frame s) (arg s) (dst s) (receipt s) q initial)), permits r o) ∧
      y.mem = spills s ∧ kept s y ∧ y.rip = b+20 ∧ y.regs.rsp = frame s ∧ y.ms = none ∧
      y.regs.r15 = ptr s ∧ y.regs.rsi = arg s ∧ y.regs.rdx = dst s ∧ y.regs.r14 = receipt s := by
      intro y hy
      simp (config := { implicitDefEqProofs := false }) [hy,code,event,traceAt,trace,Located,roll,Control,registers,kept,
        BitVec.lt_def,BitVec.le_def,word,ptr,dst,receipt,arg,buffers,Addresses.stream,Addresses.pos,Addresses.connection,location,
        Edge.src,Edge.dst,resume,BitVec.ofNat_add,BitVec.add_assoc,BitVec.sub_eq_add_neg,
        answer,opened,granted,resetCursor,finCursor,afterWrite,Cursor.pos,Cursor.room,read,write,ret,link,
        effect,again,load,store,callEffect,permits,offsets,Cpu.setReg,Regs.set,Regs.get,
        Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,
        OnStreamClose.X86_64.logic_e,OnStreamClose.X86_64.logic_ne,OnStreamClose.X86_64.eqFlag,
        OnStreamClose.X86_64.neFlag,ShellSize.X86_64.trunc_quad,Handle.X86_64.shift,Slot.X86_64.advanced,
        OnStreamClose.X86_64.zero,Cpu.push,Cpu.writeMem,Cpu.getXmm,instructions,sites,spills,
        origin,pc,live,im,grant0,image0,grant1,image1,grant2,image2,grant3,image3,grant4,image4,grant5,image5]
  obtain ⟨loc0,tr0,perm0,info⟩ := checkFrame u rfl
  have first : Segment r b s (([0,1,2,3,4,5,6,7,8] : List (Fin 231)).map (event b (ptr s) (frame s) (arg s) (dst s) (receipt s) q initial)) u := by
    rw [← tr0]
    exact loc0.run e.code (tr0.symm ▸ perm0)
  exact ⟨u,first,info⟩

theorem step_start (e : Boundary r b s q initial) (c : Cursor) :
    Progress r b s q initial ⟨.start,c⟩ := by
  intro rs path ok t inv
  obtain ⟨rfl,rfl,equal⟩ := inv
  change c = initial at equal
  subst c
  obtain ⟨conn,slot,skip,capacity,flags,wire⟩ := starting e
  have origin : s.regs.rsp = frame s+152 := by unfold frame; bv_omega
  have pc := e.entry
  have live := e.live
  have im := e.codeImage
  have add : word q.slot + ptr s = ptr s + word q.slot := BitVec.add_comm _ _
  have grant0 := (e.stack 144 (by decide)).2
  have spilled0 : Stable (scratch s) s.mem (write s.mem (frame s+word 144) s.regs.rbx) := (self (scratch s) s.mem).word (stackStore s 144 (by decide))
  have image0 := loaded e (weaken spilled0 (fun _ h => .inl h))
  have grant1 := (e.stack 136 (by decide)).2
  have spilled1 : Stable (scratch s) s.mem (write (write s.mem (frame s+word 144) s.regs.rbx) (frame s+word 136) s.regs.rbp) := spilled0.word (stackStore s 136 (by decide))
  have image1 := loaded e (weaken spilled1 (fun _ h => .inl h))
  have grant2 := (e.stack 128 (by decide)).2
  have spilled2 : Stable (scratch s) s.mem (write (write (write s.mem (frame s+word 144) s.regs.rbx) (frame s+word 136) s.regs.rbp) (frame s+word 128) s.regs.r12) := spilled1.word (stackStore s 128 (by decide))
  have image2 := loaded e (weaken spilled2 (fun _ h => .inl h))
  have grant3 := (e.stack 120 (by decide)).2
  have spilled3 : Stable (scratch s) s.mem (write (write (write (write s.mem (frame s+word 144) s.regs.rbx) (frame s+word 136) s.regs.rbp) (frame s+word 128) s.regs.r12) (frame s+word 120) s.regs.r13) := spilled2.word (stackStore s 120 (by decide))
  have image3 := loaded e (weaken spilled3 (fun _ h => .inl h))
  have grant4 := (e.stack 112 (by decide)).2
  have spilled4 : Stable (scratch s) s.mem (write (write (write (write (write s.mem (frame s+word 144) s.regs.rbx) (frame s+word 136) s.regs.rbp) (frame s+word 128) s.regs.r12) (frame s+word 120) s.regs.r13) (frame s+word 112) s.regs.r14) := spilled3.word (stackStore s 112 (by decide))
  have image4 := loaded e (weaken spilled4 (fun _ h => .inl h))
  have grant5 := (e.stack 104 (by decide)).2
  have spilled5 : Stable (scratch s) s.mem (write (write (write (write (write (write s.mem (frame s+word 144) s.regs.rbx) (frame s+word 136) s.regs.rbp) (frame s+word 128) s.regs.r12) (frame s+word 120) s.regs.r13) (frame s+word 112) s.regs.r14) (frame s+word 104) s.regs.r15) := spilled4.word (stackStore s 104 (by decide))
  have image5 := loaded e (weaken spilled5 (fun _ h => .inl h))
  have zero := e.zero
  have valid := e.valid _ _ .start
  have input1 := e.inputRead.1
  have input2 := e.inputRead.2.1
  have input3 := e.inputRead.2.2.1
  have input4 := e.inputRead.2.2.2
  have state16 := (e.stateRights _ (streamField valid 16 (by decide) (by decide)).2).1
  have state24 := (e.stateRights _ (streamField valid 24 (by decide) (by decide)).2).1
  have addConn := BitVec.add_comm (word q.conn) (ptr s)
  have addSkip := BitVec.add_comm q.skip (dst s)
  have addCap := BitVec.add_comm q.capacity (dst s+q.skip)
  have capAfter := readAside (privateOf (stackStore s 24 (by decide)) (spills s) (dst s+q.skip)) (x:=arg s+word 24) (fun _ ha g => e.inputApart _ (.inl g) (sub 24 (by decide : 24+8 ≤ 32) ha))
  have w24 := (e.stack 24 (by decide)).2
  have field0x16 := stateSkip e (spills s) (dst s+q.skip) (q.slot+16) 24 (streamField valid 16 (by decide) (by decide)) (by decide)
  have field0x24 := stateSkip e (spills s) (dst s+q.skip) (q.slot+24) 24 (streamField valid 24 (by decide) (by decide)) (by decide)
  have self24 := stored (spills s) (frame s+word 24) (dst s+q.skip)
  have other24x0 := stackOther s (spills s) (dst s+q.skip) 0 24 (by decide) (by decide) (by decide)
  have other24x8 := stackOther s (spills s) (dst s+q.skip) 8 24 (by decide) (by decide) (by decide)
  have init24 : Stable (rest s q) (spills s) (write (spills s) (frame s+word 24) (dst s+q.skip)) := (self _ _).word (stackRest s q 24 (by decide) (by decide))
  have im24 := loaded e (allChanges init24)
  have w0 := (e.stack 0 (by decide)).2
  have field1x16 := stateSkip e (write (spills s) (frame s+word 24) (dst s+q.skip)) initial.flags (q.slot+16) 0 (streamField valid 16 (by decide) (by decide)) (by decide)
  have field1x24 := stateSkip e (write (spills s) (frame s+word 24) (dst s+q.skip)) initial.flags (q.slot+24) 0 (streamField valid 24 (by decide) (by decide)) (by decide)
  have other0x24 := stackOther s (write (spills s) (frame s+word 24) (dst s+q.skip)) initial.flags 24 0 (by decide) (by decide) (by decide)
  have self0 := stored (write (spills s) (frame s+word 24) (dst s+q.skip)) (frame s+word 0) initial.flags
  have other0x8 := stackOther s (write (spills s) (frame s+word 24) (dst s+q.skip)) initial.flags 8 0 (by decide) (by decide) (by decide)
  have init0 : Stable (rest s q) (spills s) (write (write (spills s) (frame s+word 24) (dst s+q.skip)) (frame s+word 0) initial.flags) := init24.word (stackRest s q 0 (by decide) (by decide))
  have im0 := loaded e (allChanges init0)
  have w8 := (e.stack 8 (by decide)).2
  have other8x24 := stackOther s (write (write (spills s) (frame s+word 24) (dst s+q.skip)) (frame s+word 0) initial.flags) q.id 24 8 (by decide) (by decide) (by decide)
  have other8x0 := stackOther s (write (write (spills s) (frame s+word 24) (dst s+q.skip)) (frame s+word 0) initial.flags) q.id 0 8 (by decide) (by decide) (by decide)
  have self8 := stored (write (write (spills s) (frame s+word 24) (dst s+q.skip)) (frame s+word 0) initial.flags) (frame s+word 8) q.id
  have init8 : Stable (rest s q) (spills s) (write (write (write (spills s) (frame s+word 24) (dst s+q.skip)) (frame s+word 0) initial.flags) (frame s+word 8) q.id) := init0.word (stackRest s q 8 (by decide) (by decide))
  have im8 := loaded e (allChanges init8)
  simp [BitVec.lt_def,BitVec.le_def,word,ptr,dst,receipt,arg,buffers,Addresses.stream,Addresses.pos,Addresses.connection,location,
      Edge.src,Edge.dst,resume,BitVec.ofNat_add,BitVec.add_assoc,BitVec.sub_eq_add_neg,
      answer,opened,granted,resetCursor,finCursor,afterWrite,Cursor.pos,Cursor.room,read,write,ret,link,spills] at conn slot skip capacity flags wire pc live im add grant0 image0 grant1 image1 grant2 image2 grant3 image3 grant4 image4 grant5 image5 zero input1 input2 input3 input4 state16 state24 addConn addSkip addCap capAfter w24 field0x16 field0x24 self24 other24x0 other24x8 im24 w0 field1x16 field1x24 other0x24 self0 other0x8 im0 w8 other8x24 other8x0 self8 im8
  have existsMid := saveFrame e
  obtain ⟨t,lead,mt,⟨a1,a2,a3,a4,a5⟩,pcT,spT,msT,r0,r1,r2,r3⟩ := existsMid
  simp [BitVec.lt_def,BitVec.le_def,word,ptr,dst,receipt,arg,buffers,Addresses.stream,Addresses.pos,Addresses.connection,location,
      Edge.src,Edge.dst,resume,BitVec.ofNat_add,BitVec.add_assoc,BitVec.sub_eq_add_neg,
      answer,opened,granted,resetCursor,finCursor,afterWrite,Cursor.pos,Cursor.room,read,write,ret,link,spills] at mt a1 a2 a3 a4 a5 pcT spT msT r0 r1 r2 r3
  let v := roll t ([9,10,11,12,13,14] : List (Fin 231))
  have checkInput : ∀ y : Cpu, y = roll t ([9,10,11,12,13,14] : List (Fin 231)) →
      Located b t ([9,10,11,12,13,14] : List (Fin 231)) ∧
      trace t ([9,10,11,12,13,14] : List (Fin 231)) = (([9,10,11,12,13,14] : List (Fin 231)).map (event b (ptr s) (frame s) (arg s) (dst s) (receipt s) q initial)) ∧
      (∀ o ∈ (([9,10,11,12,13,14] : List (Fin 231)).map (event b (ptr s) (frame s) (arg s) (dst s) (receipt s) q initial)), permits r o) ∧
      y.mem = spills s ∧ kept s y ∧ y.rip = b+40 ∧ y.regs.rsp = frame s ∧ y.ms = none ∧
      y.regs.r15 = ptr s ∧ y.regs.rsi = arg s ∧ y.regs.r14 = receipt s ∧
      y.regs.rbx = (buffers s).connection q ∧ y.regs.rbp = (buffers s).stream q ∧
      y.regs.r12 = dst s+q.skip := by
      intro y hy
      simp (config := { implicitDefEqProofs := false }) [hy,mt,a1,a2,a3,a4,a5,pcT,spT,msT,r0,r1,r2,r3,code,event,traceAt,trace,Located,roll,Control,registers,kept,
        BitVec.lt_def,BitVec.le_def,word,ptr,dst,receipt,arg,buffers,Addresses.stream,Addresses.pos,Addresses.connection,location,
        Edge.src,Edge.dst,resume,BitVec.ofNat_add,BitVec.add_assoc,BitVec.sub_eq_add_neg,
        answer,opened,granted,resetCursor,finCursor,afterWrite,Cursor.pos,Cursor.room,read,write,ret,link,
        effect,again,load,store,callEffect,permits,offsets,Cpu.setReg,Regs.set,Regs.get,
        Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,
        OnStreamClose.X86_64.logic_e,OnStreamClose.X86_64.logic_ne,OnStreamClose.X86_64.eqFlag,
        OnStreamClose.X86_64.neFlag,ShellSize.X86_64.trunc_quad,Handle.X86_64.shift,Slot.X86_64.advanced,
        OnStreamClose.X86_64.zero,Cpu.push,Cpu.writeMem,Cpu.getXmm,instructions,sites,spills,
        conn,slot,skip,capacity,flags,wire,pc,live,im,add,grant0,image0,grant1,image1,grant2,image2,grant3,image3,grant4,image4,grant5,image5,zero,input1,input2,input3,input4,state16,state24,addConn,addSkip,addCap,capAfter,w24,field0x16,field0x24,self24,other24x0,other24x8,im24,w0,field1x16,field1x24,other0x24,self0,other0x8,im0,w8,other8x24,other8x0,self8,im8]
  obtain ⟨loc1,tr1,perm1,data⟩ := checkInput v rfl
  have second : Segment r b t (([9,10,11,12,13,14] : List (Fin 231)).map (event b (ptr s) (frame s) (arg s) (dst s) (receipt s) q initial)) v := by
    rw [← tr1]
    exact loc1.run e.code (tr1.symm ▸ perm1)
  have next : ∃ w, Segment r b t (([9,10,11,12,13,14] : List (Fin 231)).map (event b (ptr s) (frame s) (arg s) (dst s) (receipt s) q initial)) w ∧
      w.mem = spills s ∧ kept s w ∧ w.rip = b+40 ∧ w.regs.rsp = frame s ∧ w.ms = none ∧
      w.regs.r15 = ptr s ∧ w.regs.rsi = arg s ∧ w.regs.r14 = receipt s ∧
      w.regs.rbx = (buffers s).connection q ∧ w.regs.rbp = (buffers s).stream q ∧
      w.regs.r12 = dst s+q.skip := ⟨v,second,data⟩
  obtain ⟨w,body,mw,⟨g1,g2,g3,g4,g5⟩,pcW,spW,msW,p0,p1,p2,p3,p4,p5⟩ := next
  simp [BitVec.lt_def,BitVec.le_def,word,ptr,dst,receipt,arg,buffers,Addresses.stream,Addresses.pos,Addresses.connection,location,
      Edge.src,Edge.dst,resume,BitVec.ofNat_add,BitVec.add_assoc,BitVec.sub_eq_add_neg,
      answer,opened,granted,resetCursor,finCursor,afterWrite,Cursor.pos,Cursor.room,read,write,ret,link,spills] at mw g1 g2 g3 g4 g5 pcW spW msW p0 p1 p2 p3 p4 p5
  let y := roll w ([15,16,17,18,19,20,21] : List (Fin 231))
  have check : ∀ y : Cpu, y = roll w ([15,16,17,18,19,20,21] : List (Fin 231)) →
      Located b w ([15,16,17,18,19,20,21] : List (Fin 231)) ∧
      trace w ([15,16,17,18,19,20,21] : List (Fin 231)) = (([15,16,17,18,19,20,21] : List (Fin 231)).map (event b (ptr s) (frame s) (arg s) (dst s) (receipt s) q initial)) ∧
      (∀ o ∈ (([15,16,17,18,19,20,21] : List (Fin 231)).map (event b (ptr s) (frame s) (arg s) (dst s) (receipt s) q initial)), permits r o) ∧
      y.mem = (write (write (write (spills s) (frame s+word 24) (dst s+q.skip)) (frame s+word 0) initial.flags) (frame s+word 8) q.id) ∧
      Control b s q (Edge.dst q ⟨.start,initial⟩) y := by
      intro y hy
      simp (config := { implicitDefEqProofs := false }) [hy,mw,g1,g2,g3,g4,g5,pcW,spW,msW,p0,p1,p2,p3,p4,p5,code,event,traceAt,trace,Located,roll,Control,registers,kept,
        BitVec.lt_def,BitVec.le_def,word,ptr,dst,receipt,arg,buffers,Addresses.stream,Addresses.pos,Addresses.connection,location,
        Edge.src,Edge.dst,resume,BitVec.ofNat_add,BitVec.add_assoc,BitVec.sub_eq_add_neg,
        answer,opened,granted,resetCursor,finCursor,afterWrite,Cursor.pos,Cursor.room,read,write,ret,link,
        effect,again,load,store,callEffect,permits,offsets,Cpu.setReg,Regs.set,Regs.get,
        Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,
        OnStreamClose.X86_64.logic_e,OnStreamClose.X86_64.logic_ne,OnStreamClose.X86_64.eqFlag,
        OnStreamClose.X86_64.neFlag,ShellSize.X86_64.trunc_quad,Handle.X86_64.shift,Slot.X86_64.advanced,
        OnStreamClose.X86_64.zero,Cpu.push,Cpu.writeMem,Cpu.getXmm,instructions,sites,spills,
        conn,slot,skip,capacity,flags,wire,pc,live,im,add,grant0,image0,grant1,image1,grant2,image2,grant3,image3,grant4,image4,grant5,image5,zero,input1,input2,input3,input4,state16,state24,addConn,addSkip,addCap,capAfter,w24,field0x16,field0x24,self24,other24x0,other24x8,im24,w0,field1x16,field1x24,other0x24,self0,other0x8,im0,w8,other8x24,other8x0,self8,im8]
  obtain ⟨loc,tr,perm,mem,ctrl⟩ := check y rfl
  have run : Segment r b w (([15,16,17,18,19,20,21] : List (Fin 231)).map (event b (ptr s) (frame s) (arg s) (dst s) (receipt s) q initial)) y := by
    rw [← tr]
    exact loc.run e.code (tr.symm ▸ perm)
  refine ⟨y,⟨y,lead.append (body.append run),rfl⟩,?_,?_,ctrl⟩
  · rw [mem]; exact init8
  · rw [mem]; exact ((((sameCells (spilled s)).localStore (privateOf (stackStore s 24 (by decide))) (dst s+q.skip)).localStore (privateOf (stackStore s 0 (by decide))) initial.flags).localStore (privateOf (stackStore s 8 (by decide))) q.id)

end Libp2p.YamuxEmit.X86_64
