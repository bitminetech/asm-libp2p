import Proofs.StreamAppendX86_64Branch

namespace Libp2p.StreamAppend.X86_64

open X86
open ShellSize.X86_64 (mov_store zero_reg32 return_step)
open VarintLength.X86_64 (ambient may_readN writeN_outside)

set_option maxRecDepth 8000
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false

def finishRoute : List Nat := [11,12,13,14,15]

def storeAdvance (t : Cpu) (p v : Val) (n : Nat) : Cpu :=
  ({t with mem := t.mem.writeSize .q p v}).setRip (address t.rip n)

def resultZero (t : Cpu) : Cpu :=
  ((t.undefBit.2.setFlags (Flags.logic .d 0 t.undefBit.1 t.flags)).setReg .d .rax 0).setRip
    (address t.rip 2)

def finishReturn (t : Cpu) (stop : Val) : Cpu :=
  (t.setReg .q .rsp (t.regs.rsp + 8)).setRip stop

theorem memoryOutside (mem : Mem) (words : List (Val × Val)) (a : Val)
    (away : ∀ w ∈ words, ¬ InBytes a w.1 8) :
    (words.foldl (fun m (p,v) => m.writeSize .q p v) mem).read a = mem.read a := by
  induction words generalizing mem with
  | nil => rfl
  | cons w rest ih =>
    cases w with
    | mk p v =>
      change (rest.foldl (fun m (p,v) => m.writeSize .q p v) (mem.writeSize .q p v)).read a = _
      rw [ih _ (fun k used => away k (List.mem_cons_of_mem _ used))]
      rw [Mem.writeSize,Size.bytes,writeN_outside _ _ _ _ 8]
      intro j fit eq
      exact away (p,v) List.mem_cons_self ⟨⟨j,fit⟩,eq⟩

structure Completed (i : Input) (s t : Cpu) : Prop where
  result : t.regs.rax = 0
  memory : t.mem = referenceMemory i s.mem
  pc : t.rip = s.mem.readSize .q s.regs.rsp
  stack : t.regs.rsp = s.regs.rsp + 8
  live : t.ms = s.ms
  registers : ∀ r : GPR, r ∉ [.rax,.rsi,.rdx,.rcx,.r8,.rsp] → t.regs.get r = s.regs.get r
  ambientEq : ambient t = ambient s
  oracle : t.oracle.bits = s.oracle.bits

theorem finish {base : Val} {i : Input} {s t : Cpu}
    (e : Entry base i s) (l : Linked i s t) (pc : t.rip = site base 11) :
    Ready base i s.regs.rsp t finishRoute ∧ Completed i s (replay t finishRoute) := by
  let a := storeAdvance t (address i.slot tailOffset) i.incoming.offset 4
  let b := sumStep a .r8 .rax 3
  let c := storeAdvance b (address i.slot bytesOffset) (oldCount i + incomingLength i) 4
  let d := resultZero c
  let f := finishReturn d (s.mem.readSize .q s.regs.rsp)
  have live : t.ms = none := l.fields.live
  have addition : oldCount i + incomingLength i = BitVec.ofNat 64 (pending (reference i)) := by
    rw [pendingAppend i e.wellFormed, BitVec.ofNat_add]
    rfl
  have codeT : ImageLoaded base t.mem := by
    rw [l.memory]
    exact imageAtWrite e e.loaded (updatedLink i,i.incoming.offset) (by simp [writes])
  have codeA : ImageLoaded base a.mem := imageAtWrite e codeT (address i.slot tailOffset,i.incoming.offset) (by simp [writes])
  have codeC : ImageLoaded base c.mem := by
    change ImageLoaded base (a.mem.writeSize .q (address i.slot bytesOffset) (oldCount i+incomingLength i))
    rw [addition]
    exact imageAtWrite e codeA (address i.slot bytesOffset,BitVec.ofNat 64 (pending (reference i))) (by simp [writes])
  have slotT : t.regs.get .rdx = i.slot := l.fields.slot
  have offsetT : t.regs.get .rsi = i.incoming.offset := l.fields.offset
  have step11 : step instructions[11]! t = a := by
    change step ⟨.mov .q (.mem {base := some .rdx, disp := 96}) (.reg .rsi),4⟩ t = _
    rw [mov_store t .rsi .rdx 96 4 live,slotT,offsetT]
    rfl
  have step12 : step instructions[12]! a = b := sumStep_eq a .r8 .rax 3 live
  have slotB : b.regs.get .rdx = i.slot := l.fields.slot
  have countB : b.regs.get .r8 = oldCount i + incomingLength i := by
    change t.regs.get .r8 + t.regs.get .rax = _
    rw [show t.regs.get .r8 = oldCount i from l.fields.count, show t.regs.get .rax = incomingLength i from l.fields.length]
  have step13 : step instructions[13]! b = c := by
    change step ⟨.mov .q (.mem {base := some .rdx, disp := 104}) (.reg .r8),4⟩ b = _
    rw [mov_store b .r8 .rdx 104 4 live,slotB,countB]
    rfl
  have step14 : step instructions[14]! c = d := zero_reg32 c .rax 2 live
  have memF : c.mem = referenceMemory i s.mem := by
    change (t.mem.writeSize .q (address i.slot tailOffset) i.incoming.offset).writeSize .q
      (address i.slot bytesOffset) (oldCount i + incomingLength i) = _
    rw [l.memory,addition]
    rfl
  have stackD : d.regs.rsp = s.regs.rsp := l.fields.stack
  have returnWord : d.mem.readSize .q d.regs.rsp = s.mem.readSize .q s.regs.rsp := by
    change c.mem.readSize .q d.regs.rsp = _
    rw [stackD,memF]
    apply may_readN
    intro j fit
    apply memoryOutside
    intro w allowed hit
    obtain ⟨k,h⟩ := hit
    have inside := writeSpan e.wellFormed allowed k
    obtain ⟨n,hn,eq⟩ := inside
    have owned : InBytes (address s.regs.rsp j) i.state i.extent := ⟨⟨n,hn⟩,h.trans eq⟩
    exact (e.owned _ owned).2.2 ⟨⟨j,fit⟩,rfl⟩
  have step15 : step instructions[15]! d = f := by
    change step ⟨.ret,1⟩ d = _
    have valid : canonical (d.mem.readSize .q (d.regs.get .rsp)) = true := by
      change canonical (d.mem.readSize .q d.regs.rsp) = true
      rw [returnWord]
      exact e.returnCanonical
    rw [return_step d live valid]
    change (d.setReg .q .rsp (d.regs.rsp + 8)).setRip (d.mem.readSize .q d.regs.rsp) = _
    rw [returnWord]
    rfl
  have pcA : a.rip = site base 12 := by
    change t.rip + 4#64 = _
    rw [pc]
    simp [site,offsets,BitVec.add_assoc]
  have pcB : b.rip = site base 13 := by
    change a.rip + 3#64 = _
    rw [pcA]
    simp [site,offsets,BitVec.add_assoc]
  have pcC : c.rip = site base 14 := by
    change b.rip + 4#64 = _
    rw [pcB]
    simp [site,offsets,BitVec.add_assoc]
  have pcD : d.rip = site base 15 := by
    change c.rip + 2#64 = _
    rw [pcC]
    simp [site,offsets,BitVec.add_assoc]
  constructor
  · unfold finishRoute
    refine .next (by decide) codeT live pc ?_ ?_
    · simp [observation,instructions,sites,YamuxHeader.X86_64.candidateDataAccess,
        YamuxHeader.X86_64.operandAccess,Ea.addr,Ea.offset,Size.bytes,eventAt,data,pc,slotT,address,tailOffset]
    rw [step11]
    refine .next (by decide) codeA live pcA (congrArg (fun r => (r, ([] : List Access))) pcA) ?_
    rw [step12]
    refine .next (by decide) codeA live pcB ?_ ?_
    · simp [observation,instructions,sites,YamuxHeader.X86_64.candidateDataAccess,
        YamuxHeader.X86_64.operandAccess,Ea.addr,Ea.offset,Size.bytes,eventAt,data,pcB,slotB,address,bytesOffset]
    rw [step13]
    refine .next (by decide) codeC live pcC (congrArg (fun r => (r, ([] : List Access))) pcC) ?_
    rw [step14]
    refine .next (by decide) codeC live pcD ?_ (.done _)
    change (d.rip, [(false,d.regs.rsp,8)]) = _
    rw [pcD,stackD]
    rfl
  · simp only [replay,finishRoute]
    rw [step11,step12,step13,step14,step15]
    refine ⟨rfl,memF,rfl,?_,live.trans e.running.symm,?_,l.fields.ambientEq,?_⟩
    · change d.regs.rsp + 8 = _
      rw [stackD]
    · intro reg keep
      change f.regs.get reg = s.regs.get reg
      have preserved : f.regs.get reg = t.regs.get reg := by
        cases reg <;> first | rfl | simp_all
      rw [preserved]
      exact l.fields.kept reg (fun m => keep (by simp_all))
    · exact l.fields.oracle ▸ rfl

end Libp2p.StreamAppend.X86_64
