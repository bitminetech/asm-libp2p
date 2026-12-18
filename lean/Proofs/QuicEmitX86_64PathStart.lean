import Proofs.QuicEmitX86_64Words
namespace Libp2p.QuicEmit.X86_64
open X86 hiding Region
open VarintPut.X86_64 (Region Observation)
open PeerRelease.X86_64 (Rights)

attribute [local instance] stream_handlePlacement
attribute [local instance] qresetPlacement


set_option maxRecDepth 18000
set_option maxHeartbeats 3200000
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
    effectWith back 6 s = ((s.setFlags (Flags.sub .q s.regs.rsp 72 s.flags)).setReg .q .rsp (s.regs.rsp-72)).setRip (s.rip+4) := rfl
@[local simp] private theorem fx7 (back : Cpu → Cpu) (s : Cpu) :
    effectWith back 7 s = (s.setReg .q .r15 s.regs.rdi).setRip (s.rip+3) := rfl
@[local simp] private theorem fx8 (back : Cpu → Cpu) (s : Cpu) :
    effectWith back 8 s = (s.setReg .q .r13 s.regs.rdx).setRip (s.rip+3) := rfl
@[local simp] private theorem fx9 (back : Cpu → Cpu) (s : Cpu) :
    effectWith back 9 s = load s .rbx (s.regs.rsi) 3 := rfl
@[local simp] private theorem fx10 (back : Cpu → Cpu) (s : Cpu) :
    effectWith back 10 s = load s .rbp (s.regs.rsi+8) 4 := rfl
@[local simp] private theorem fx11 (back : Cpu → Cpu) (s : Cpu) :
    effectWith back 11 s = ((s.setFlags (Flags.add .q s.regs.rbp s.regs.r15 s.flags)).setReg .q .rbp (s.regs.rbp+s.regs.r15)).setRip (s.rip+3) := rfl
@[local simp] private theorem fx12 (back : Cpu → Cpu) (s : Cpu) :
    effectWith back 12 s = load s .rax (s.regs.rbp+24) 4 := rfl
@[local simp] private theorem fx13 (back : Cpu → Cpu) (s : Cpu) :
    effectWith back 13 s = store s (s.regs.rsp) s.regs.rax 4 := rfl
@[local simp] private theorem fx14 (back : Cpu → Cpu) (s : Cpu) :
    effectWith back 14 s = load s .rax (s.regs.rbp+16) 4 := rfl
@[local simp] private theorem fx15 (back : Cpu → Cpu) (s : Cpu) :
    effectWith back 15 s = store s (s.regs.rsp+8) s.regs.rax 5 := rfl

theorem step_start (e : Boundary r b s q initial) (c : Cursor) :
    Progress r b s q initial ⟨.start,c⟩ := by
  intro rs path ok t inv
  obtain ⟨rfl,rfl,equal⟩ := inv
  change c = initial at equal
  subst c
  obtain ⟨conn,slot,flags,wire⟩ := starting e
  have origin : s.regs.rsp = frame s+120 := by unfold frame; bv_omega
  have pc := e.entry
  have live := e.live
  have im := e.codeImage
  have add : word q.slot + ptr s = ptr s + word q.slot := BitVec.add_comm _ _
  have grant0 := (e.stack 112 (by decide)).2
  have spilled0 : Stable (scratch s) s.mem (write s.mem (frame s+word 112) s.regs.rbx) := (self (scratch s) s.mem).word (stackStore s 112 (by decide))
  have image0 := loaded e (weaken spilled0 (fun _ h => .inl h))
  have grant1 := (e.stack 104 (by decide)).2
  have spilled1 : Stable (scratch s) s.mem (write (write s.mem (frame s+word 112) s.regs.rbx) (frame s+word 104) s.regs.rbp) := spilled0.word (stackStore s 104 (by decide))
  have image1 := loaded e (weaken spilled1 (fun _ h => .inl h))
  have grant2 := (e.stack 96 (by decide)).2
  have spilled2 : Stable (scratch s) s.mem (write (write (write s.mem (frame s+word 112) s.regs.rbx) (frame s+word 104) s.regs.rbp) (frame s+word 96) s.regs.r12) := spilled1.word (stackStore s 96 (by decide))
  have image2 := loaded e (weaken spilled2 (fun _ h => .inl h))
  have grant3 := (e.stack 88 (by decide)).2
  have spilled3 : Stable (scratch s) s.mem (write (write (write (write s.mem (frame s+word 112) s.regs.rbx) (frame s+word 104) s.regs.rbp) (frame s+word 96) s.regs.r12) (frame s+word 88) s.regs.r13) := spilled2.word (stackStore s 88 (by decide))
  have image3 := loaded e (weaken spilled3 (fun _ h => .inl h))
  have grant4 := (e.stack 80 (by decide)).2
  have spilled4 : Stable (scratch s) s.mem (write (write (write (write (write s.mem (frame s+word 112) s.regs.rbx) (frame s+word 104) s.regs.rbp) (frame s+word 96) s.regs.r12) (frame s+word 88) s.regs.r13) (frame s+word 80) s.regs.r14) := spilled3.word (stackStore s 80 (by decide))
  have image4 := loaded e (weaken spilled4 (fun _ h => .inl h))
  have grant5 := (e.stack 72 (by decide)).2
  have spilled5 : Stable (scratch s) s.mem (write (write (write (write (write (write s.mem (frame s+word 112) s.regs.rbx) (frame s+word 104) s.regs.rbp) (frame s+word 96) s.regs.r12) (frame s+word 88) s.regs.r13) (frame s+word 80) s.regs.r14) (frame s+word 72) s.regs.r15) := spilled4.word (stackStore s 72 (by decide))
  have image5 := loaded e (weaken spilled5 (fun _ h => .inl h))
  have input1 := e.inputRead.1
  have input2 := e.inputRead.2
  have state16 := (e.stateRights _ (streamField q 16 (by decide) (by decide)).2).1
  have state24 := (e.stateRights _ (streamField q 24 (by decide) (by decide)).2).1
  have w0 := (e.stack 0 (by decide)).2
  have w8 := (e.stack 8 (by decide)).2
  have keepWire := stateSkip e (spills s) initial.flags (q.slot+16) 0 (streamField q 16 (by decide) (by decide)) (by decide)
  have init0 : Stable (rest s q) (spills s) (write (spills s) (frame s+word 0) initial.flags) :=
    (self _ _).word (stackRest s q 0 (by decide) (by decide))
  have init8 : Stable (rest s q) (spills s) (write (write (spills s) (frame s+word 0) initial.flags) (frame s+8) q.wire) :=
    init0.word (stackRest s q 8 (by decide) (by decide))
  have im0 := loaded e (allChanges init0)
  have store0 := stored (spills s) (frame s) initial.flags
  have store8 := stored (write (spills s) (frame s) initial.flags) (frame s+8) q.wire
  have keep0 := stackOther s (write (spills s) (frame s) initial.flags) q.wire 0 8 (by decide) (by decide) (by decide)
  simp (config := { implicitDefEqProofs := false }) [word,ptr,dst,arg,buffers,Addresses.stream,Addresses.pos,Addresses.events,location,
      Edge.src,Edge.dst,resume,BitVec.ofNat_add,BitVec.add_assoc,BitVec.sub_eq_add_neg,
      extra,answer,opened,bump,afterWrite,read,write,ret,link,spills] at conn slot flags wire pc live im add grant0 image0 grant1 image1 grant2 image2 grant3 image3 grant4 image4 grant5 image5 input1 input2 state16 state24 w0 w8 keepWire im0 store0 store8 keep0
  let y := roll s (code q ⟨.start,initial⟩)
  have check : ∀ y : Cpu, y = roll s (code q ⟨.start,initial⟩) →
      Located b s (code q ⟨.start,initial⟩) ∧
      trace s (code q ⟨.start,initial⟩) = traceAt b (ptr s) (frame s) (arg s) (dst s) q ⟨.start,initial⟩ ∧
      (∀ o ∈ traceAt b (ptr s) (frame s) (arg s) (dst s) q ⟨.start,initial⟩, permits r o) ∧
      y.mem = (write (write (spills s) (frame s) initial.flags) (frame s+8) q.wire) ∧
      Control b s q (Edge.dst q ⟨.start,initial⟩) y := by
    intro y hy
    simp (config := { implicitDefEqProofs := false }) [hy,code,event,traceAt,trace,Located,roll,Control,registers,kept,QReset.status,QEvent.status,
        word,ptr,dst,arg,buffers,Addresses.stream,Addresses.pos,Addresses.events,location,
        Edge.src,Edge.dst,resume,BitVec.ofNat_add,BitVec.add_assoc,BitVec.sub_eq_add_neg,
        extra,answer,opened,bump,afterWrite,read,write,ret,link,
        effect,again,load,store,callEffect,permits,offsets,Cpu.setReg,Regs.set,Regs.get,
        Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,
        OnStreamClose.X86_64.logic_e,OnStreamClose.X86_64.logic_ne,OnStreamClose.X86_64.eqFlag,
        OnStreamClose.X86_64.neFlag,ShellSize.X86_64.trunc_quad,Handle.X86_64.shift,Slot.X86_64.advanced,
        OnStreamClose.X86_64.zero,Cpu.push,Cpu.writeMem,Cpu.getXmm,instructions,sites,spills,
        origin,conn,slot,flags,wire,pc,live,im,add,grant0,image0,grant1,image1,grant2,image2,grant3,image3,grant4,image4,grant5,image5,input1,input2,state16,state24,w0,w8,keepWire,im0,store0,store8,keep0]
  obtain ⟨loc,tr,perm,mem,ctrl⟩ := check y rfl
  have run : Segment r b s (traceAt b (ptr s) (frame s) (arg s) (dst s) q ⟨.start,initial⟩) y := by
    rw [← tr]
    exact loc.run e.code (tr.symm ▸ perm)
  refine ⟨y,⟨y,run,rfl⟩,?_,?_,ctrl⟩
  · rw [mem]
    simpa only [word,BitVec.add_zero] using init8
  · rw [mem]
    have localEdits := ((sameCells (spilled s)).localStore (privateOf (stackStore s 0 (by decide))) initial.flags).localStore
      (privateOf (stackStore s 8 (by decide))) q.wire
    simp only [word,BitVec.add_zero] at localEdits
    exact localEdits

end Libp2p.QuicEmit.X86_64
