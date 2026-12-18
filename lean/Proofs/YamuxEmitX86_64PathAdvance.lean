import Proofs.YamuxEmitX86_64Header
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

@[local simp] private theorem fx169 (back : Cpu → Cpu) (s : Cpu) :
    effectWith back 169 s = load s .rax (s.regs.rsp+80) 5 := rfl
@[local simp] private theorem fx170 (back : Cpu → Cpu) (s : Cpu) :
    effectWith back 170 s = load s .r10 (s.regs.rsp+64) 5 := rfl
@[local simp] private theorem fx171 (back : Cpu → Cpu) (s : Cpu) :
    effectWith back 171 s = store s (s.regs.rax) s.regs.r10 3 := rfl
@[local simp] private theorem fx172 (back : Cpu → Cpu) (s : Cpu) :
    effectWith back 172 s = (s.setReg .d .r10 (s.mem.readSize .d (s.regs.rsp+72))).setRip (s.rip+5) := rfl
@[local simp] private theorem fx173 (back : Cpu → Cpu) (s : Cpu) :
    effectWith back 173 s = ({s with mem := s.mem.writeSize .d (s.regs.rax+8) (Value.trunc .d s.regs.r10)} : Cpu).setRip (s.rip+4) := rfl
@[local simp] private theorem fx174 (back : Cpu → Cpu) (s : Cpu) :
    effectWith back 174 s = ((s.setFlags (Flags.add .q s.regs.rax 12 s.flags)).setReg .q .rax (s.regs.rax+12)).setRip (s.rip+4) := rfl
@[local simp] private theorem fx175 (back : Cpu → Cpu) (s : Cpu) :
    effectWith back 175 s = ((s.setFlags (Flags.add .q s.regs.rax (s.mem.readSize .q (s.regs.rsp+16)) s.flags)).setReg .q .rax (s.regs.rax+(s.mem.readSize .q (s.regs.rsp+16)))).setRip (s.rip+5) := rfl
@[local simp] private theorem fx176 (back : Cpu → Cpu) (s : Cpu) :
    effectWith back 176 s = (s.setReg .q .r12 s.regs.rax).setRip (s.rip+3) := rfl
@[local simp] private theorem fx177 (back : Cpu → Cpu) (s : Cpu) :
    effectWith back 177 s = load s .rax (s.regs.rsp+16) 5 := rfl
@[local simp] private theorem fx178 (back : Cpu → Cpu) (s : Cpu) :
    effectWith back 178 s = store (s.setFlags (Flags.sub .q (s.mem.readSize .q (s.regs.rbp+64)) s.regs.rax s.flags)) (s.regs.rbp+64) ((s.mem.readSize .q (s.regs.rbp+64))-s.regs.rax) 4 := rfl
@[local simp] private theorem fx179 (back : Cpu → Cpu) (s : Cpu) :
    effectWith back 179 s = back s := rfl

private theorem roll_append_last (v : Cpu) (xs : List (Fin 231)) (j : Fin 231) :
    roll v (xs ++ [j]) = effect j (roll v xs) := by
  induction xs generalizing v with
  | nil => rfl
  | cons i xs ih => exact ih (effect i v)

private theorem loopBack (w : Cpu) (h : w.rip = b+785) (ok : canonical (b+546) = true) :
    effect 179 w = w.setRip (b+546) := by
  rw [effect,fx179,again,h]
  rw [show b+785+BitVec.ofNat 64 5+(-244) = b+546 by bv_omega]
  simp only [Cpu.setRipChecked,ok,if_true,Cpu.setRip]

private theorem finishPayload (v : Cpu) (c : Cursor) (n : Word)
    (pcV : v.rip = b+764) (spV : v.regs.rsp = frame s) (liveV : v.ms = none)
    (keptV : kept s v)
    (outV : v.regs.rax = (buffers s).pos q c)
    (connV : v.regs.rbx = (buffers s).connection q)
    (streamV : v.regs.rbp = (buffers s).stream q)
    (limitV : v.regs.r13 = dst s+q.skip+q.capacity)
    (addrV : v.regs.r14 = receipt s) (stateV : v.regs.r15 = ptr s)
    (flagsV : read v.mem (frame s) = c.flags) (wireV : read v.mem (frame s+8) = q.id)
    (startV : read v.mem (frame s+24) = dst s+q.skip)
    (countV : read v.mem (frame s+16) = n)
    (creditV : read v.mem ((buffers s).stream q+64) = c.credit)
    (nextImage : ImageLoaded b v.mem)
    (endImage : ImageLoaded b (write v.mem ((buffers s).stream q+64) (c.credit-n)))
    (old64x0 : read (write v.mem ((buffers s).stream q+64) (c.credit-n)) (frame s) = read v.mem (frame s))
    (old64x8 : read (write v.mem ((buffers s).stream q+64) (c.credit-n)) (frame s+8) = read v.mem (frame s+8))
    (old64x24 : read (write v.mem ((buffers s).stream q+64) (c.credit-n)) (frame s+24) = read v.mem (frame s+24))
    (countRead : r.read (frame s+16) 8) (canon : canonical (b+546) = true)
    (stateR64 : r.read ((buffers s).stream q+64) 8) (stateW64 : r.write ((buffers s).stream q+64) 8) :
    ∀ y : Cpu, y = roll v ([174,175,176,177,178,179] : List (Fin 231)) →
      Located b v ([174,175,176,177,178,179] : List (Fin 231)) ∧
      trace v ([174,175,176,177,178,179] : List (Fin 231)) = (([174,175,176,177,178,179] : List (Fin 231)).map (event b (ptr s) (frame s) (arg s) (dst s) (receipt s) q c)) ∧
      (∀ o ∈ (([174,175,176,177,178,179] : List (Fin 231)).map (event b (ptr s) (frame s) (arg s) (dst s) (receipt s) q c)), permits r o) ∧
      y.mem = (write v.mem ((buffers s).stream q+64) (c.credit-n)) ∧
      Control b s q ⟨.loop,{c with used:=c.used+12+n}⟩ y := by
    obtain ⟨k1V,k2V,k3V,k4V,k5V⟩ := keptV
    simp [word,ptr,dst,receipt,buffers,Addresses.stream,Addresses.pos,Addresses.connection,Cursor.pos,read,write,BitVec.add_assoc] at outV connV streamV limitV addrV stateV flagsV wireV startV countV creditV endImage old64x0 old64x8 old64x24 countRead canon stateR64 stateW64 pcV
    intro y hy
    let w := roll v ([174,175,176,177,178] : List (Fin 231))
    have wpc : w.rip = b+785 := by as_aux_lemma =>
      simp (config := { implicitDefEqProofs := false }) [w,roll,effect,store,load,Cpu.setRip,Cpu.setReg,Cpu.setFlags,pcV,BitVec.add_assoc]
    have last : y = w.setRip (b+546) := by as_aux_lemma =>
      rw [hy]
      rw [show ([174,175,176,177,178,179] : List (Fin 231)) = [174,175,176,177,178] ++ [179] by rfl,roll_append_last]
      exact loopBack w wpc canon
    refine ⟨?_,?_,?_,?_,?_⟩
    · as_aux_lemma =>
        simp (config := { implicitDefEqProofs := false }) [last,w,code,event,traceAt,trace,Located,roll,Control,registers,kept,
            BitVec.lt_def,BitVec.le_def,word,ptr,dst,receipt,arg,buffers,Addresses.stream,Addresses.pos,Addresses.connection,location,
            Edge.src,Edge.dst,resume,BitVec.ofNat_add,BitVec.add_assoc,
            answer,opened,granted,resetCursor,finCursor,afterWrite,Cursor.pos,Cursor.room,read,write,ret,link,
            effect,again,load,store,callEffect,permits,offsets,Cpu.setReg,Regs.set,Regs.get,
            Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,
            OnStreamClose.X86_64.logic_e,OnStreamClose.X86_64.logic_ne,OnStreamClose.X86_64.eqFlag,
            OnStreamClose.X86_64.neFlag,ShellSize.X86_64.trunc_quad,Handle.X86_64.shift,Slot.X86_64.advanced,
            OnStreamClose.X86_64.zero,Cpu.push,Cpu.writeMem,Cpu.getXmm,instructions,sites,BitVec.ofNat_toNat,mask80,ne80,trunc80,d80,
            pcV,spV,liveV,k1V,k2V,k3V,k4V,k5V,outV,connV,streamV,limitV,addrV,stateV,flagsV,wireV,startV,countV,creditV,nextImage,endImage,old64x0,old64x8,old64x24,countRead,canon,stateR64,stateW64]
    · as_aux_lemma =>
        simp (config := { implicitDefEqProofs := false }) [last,w,code,event,traceAt,trace,Located,roll,Control,registers,kept,
            BitVec.lt_def,BitVec.le_def,word,ptr,dst,receipt,arg,buffers,Addresses.stream,Addresses.pos,Addresses.connection,location,
            Edge.src,Edge.dst,resume,BitVec.ofNat_add,BitVec.add_assoc,
            answer,opened,granted,resetCursor,finCursor,afterWrite,Cursor.pos,Cursor.room,read,write,ret,link,
            effect,again,load,store,callEffect,permits,offsets,Cpu.setReg,Regs.set,Regs.get,
            Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,
            OnStreamClose.X86_64.logic_e,OnStreamClose.X86_64.logic_ne,OnStreamClose.X86_64.eqFlag,
            OnStreamClose.X86_64.neFlag,ShellSize.X86_64.trunc_quad,Handle.X86_64.shift,Slot.X86_64.advanced,
            OnStreamClose.X86_64.zero,Cpu.push,Cpu.writeMem,Cpu.getXmm,instructions,sites,BitVec.ofNat_toNat,mask80,ne80,trunc80,d80,
            pcV,spV,liveV,k1V,k2V,k3V,k4V,k5V,outV,connV,streamV,limitV,addrV,stateV,flagsV,wireV,startV,countV,creditV,nextImage,endImage,old64x0,old64x8,old64x24,countRead,canon,stateR64,stateW64]
    · as_aux_lemma =>
        simp (config := { implicitDefEqProofs := false }) [last,w,code,event,traceAt,trace,Located,roll,Control,registers,kept,
            BitVec.lt_def,BitVec.le_def,word,ptr,dst,receipt,arg,buffers,Addresses.stream,Addresses.pos,Addresses.connection,location,
            Edge.src,Edge.dst,resume,BitVec.ofNat_add,BitVec.add_assoc,
            answer,opened,granted,resetCursor,finCursor,afterWrite,Cursor.pos,Cursor.room,read,write,ret,link,
            effect,again,load,store,callEffect,permits,offsets,Cpu.setReg,Regs.set,Regs.get,
            Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,
            OnStreamClose.X86_64.logic_e,OnStreamClose.X86_64.logic_ne,OnStreamClose.X86_64.eqFlag,
            OnStreamClose.X86_64.neFlag,ShellSize.X86_64.trunc_quad,Handle.X86_64.shift,Slot.X86_64.advanced,
            OnStreamClose.X86_64.zero,Cpu.push,Cpu.writeMem,Cpu.getXmm,instructions,sites,BitVec.ofNat_toNat,mask80,ne80,trunc80,d80,
            pcV,spV,liveV,k1V,k2V,k3V,k4V,k5V,outV,connV,streamV,limitV,addrV,stateV,flagsV,wireV,startV,countV,creditV,nextImage,endImage,old64x0,old64x8,old64x24,countRead,canon,stateR64,stateW64]
    · as_aux_lemma =>
        simp (config := { implicitDefEqProofs := false }) [last,w,code,event,traceAt,trace,Located,roll,Control,registers,kept,
            BitVec.lt_def,BitVec.le_def,word,ptr,dst,receipt,arg,buffers,Addresses.stream,Addresses.pos,Addresses.connection,location,
            Edge.src,Edge.dst,resume,BitVec.ofNat_add,BitVec.add_assoc,
            answer,opened,granted,resetCursor,finCursor,afterWrite,Cursor.pos,Cursor.room,read,write,ret,link,
            effect,again,load,store,callEffect,permits,offsets,Cpu.setReg,Regs.set,Regs.get,
            Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,
            OnStreamClose.X86_64.logic_e,OnStreamClose.X86_64.logic_ne,OnStreamClose.X86_64.eqFlag,
            OnStreamClose.X86_64.neFlag,ShellSize.X86_64.trunc_quad,Handle.X86_64.shift,Slot.X86_64.advanced,
            OnStreamClose.X86_64.zero,Cpu.push,Cpu.writeMem,Cpu.getXmm,instructions,sites,BitVec.ofNat_toNat,mask80,ne80,trunc80,d80,
            pcV,spV,liveV,k1V,k2V,k3V,k4V,k5V,outV,connV,streamV,limitV,addrV,stateV,flagsV,wireV,startV,countV,creditV,nextImage,endImage,old64x0,old64x8,old64x24,countRead,canon,stateR64,stateW64]
    · as_aux_lemma =>
        simp (config := { implicitDefEqProofs := false }) [last,w,code,event,traceAt,trace,Located,roll,Control,registers,kept,
            BitVec.lt_def,BitVec.le_def,word,ptr,dst,receipt,arg,buffers,Addresses.stream,Addresses.pos,Addresses.connection,location,
            Edge.src,Edge.dst,resume,BitVec.ofNat_add,BitVec.add_assoc,
            answer,opened,granted,resetCursor,finCursor,afterWrite,Cursor.pos,Cursor.room,read,write,ret,link,
            effect,again,load,store,callEffect,permits,offsets,Cpu.setReg,Regs.set,Regs.get,
            Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,
            OnStreamClose.X86_64.logic_e,OnStreamClose.X86_64.logic_ne,OnStreamClose.X86_64.eqFlag,
            OnStreamClose.X86_64.neFlag,ShellSize.X86_64.trunc_quad,Handle.X86_64.shift,Slot.X86_64.advanced,
            OnStreamClose.X86_64.zero,Cpu.push,Cpu.writeMem,Cpu.getXmm,instructions,sites,BitVec.ofNat_toNat,mask80,ne80,trunc80,d80,
            pcV,spV,liveV,k1V,k2V,k3V,k4V,k5V,outV,connV,streamV,limitV,addrV,stateV,flagsV,wireV,startV,countV,creditV,nextImage,endImage,old64x0,old64x8,old64x24,countRead,canon,stateR64,stateW64]

theorem step_advance (e : Boundary r b s q initial) (c : Cursor) (h : Chunk) (xs : List Chunk) :
    Progress r b s q initial ⟨.advance h xs,c⟩ := by
  intro rs path ok t inv
  obtain ⟨st,agree,control⟩ := inv
  obtain ⟨pc,sp,live,⟨k1,k2,k3,k4,k5⟩,⟨conn,stream,pos,limit,addr,state,flags,wire,start,ext⟩,ans⟩ := control
  have changeAll := allChanges st
  have im := loaded e changeAll
  have canon := e.branches 546 (by decide)
  have queue : c.queue = h::xs := ok.1
  have testOk : c.credit ≠ 0 ∧ ¬c.room q < 13 := ok.2
  try simp [needsClose,bit] at testOk
  obtain ⟨ok1,ok2⟩ := testOk
  have valid : Ready q c := e.valid _ _ path
  have difference : dst s+q.skip+q.capacity - (dst s+c.pos q) = c.room q := by unfold Cursor.pos Cursor.room; bv_omega
  have space : ¬ c.room q < 12 := by have h13 : ¬ c.room q < 13 := ok.2.2; bv_omega
  have enough := headerFits valid space
  obtain ⟨dest,bytes⟩ := ans
  have published := publishEq e enough (writing q c h).header t.mem bytes
  have stable := publishRest enough (writing q c h).header st
  have nextImage := loaded e (allChanges stable)
  have low := e.outputWrite (c.pos q).toNat 8 (by omega)
  have high := e.outputWrite ((c.pos q).toNat+8) 4 (by omega)
  have part := firstWrite s enough t.mem (read t.mem ((buffers s).args+32))
  have middle : Stable (rest s q) (spills s) (write t.mem ((buffers s).pos q c) (read t.mem ((buffers s).args+32))) := by
    exact fun x hx => (part _ (fun y => hx (.inr (.inr (.inr (.inr y)))))).trans (st _ hx)
  have midImage := loaded e (allChanges middle)
  have writeLow := low
  have writeHigh := high
  have readTail := e.headerRead
  have read64 := (e.stack 64 (by decide)).1
  have read80 := (e.stack 80 (by decide)).1
  have cr : read t.mem ((buffers s).stream q+64) = c.credit := by
    have d := readState e agree _ (streamField valid 64 (by decide) (by decide))
    have j := e.view.pending rs c h xs path
    simp only [model,word,Addresses.stream,buffers,BitVec.ofNat_add,BitVec.add_assoc] at d j ⊢
    exact d.trans j
  have prior0 := priorStack e enough (writing q c h).header t.mem 0 (by decide)
  have prior8 := priorStack e enough (writing q c h).header t.mem 8 (by decide)
  have prior16 := priorStack e enough (writing q c h).header t.mem 16 (by decide)
  have prior24 := priorStack e enough (writing q c h).header t.mem 24 (by decide)
  have countRead := (e.stack 16 (by decide)).1
  have fit64 := streamField valid 64 (by decide) (by decide)
  have priorState64 := priorState e enough (writing q c h).header t.mem _ fit64
  have stateR64 := (e.stateRights _ fit64.2).1
  have stateW64 := (e.stateRights _ fit64.2).2
  have old64x0 := stackSkip e (publish s q c (writing q c h).header t.mem) (c.credit-ChunkTake.count (take q c h)) 0 _ (by decide) fit64
  have old64x8 := stackSkip e (publish s q c (writing q c h).header t.mem) (c.credit-ChunkTake.count (take q c h)) 8 _ (by decide) fit64
  have old64x24 := stackSkip e (publish s q c (writing q c h).header t.mem) (c.credit-ChunkTake.count (take q c h)) 24 _ (by decide) fit64
  have stable64 := stable.word (v:=(c.credit-ChunkTake.count (take q c h))) (stateWord s q _ fit64)
  simp only [word,BitVec.ofNat_add,BitVec.ofNat_toNat] at writeLow writeHigh
  have endImage := loaded e (allChanges stable64)
  simp [BitVec.lt_def,BitVec.le_def,word,ptr,dst,receipt,arg,buffers,Addresses.stream,Addresses.pos,Addresses.connection,location,
      Edge.src,Edge.dst,resume,BitVec.ofNat_add,BitVec.add_assoc,
      answer,opened,granted,resetCursor,finCursor,afterWrite,Cursor.pos,Cursor.room,read,write,ret,link,BitVec.ofNat_toNat] at conn stream pos limit addr state flags wire start pc sp live k1 k2 k3 k4 k5 im canon ok1 ok2 ext difference dest published nextImage midImage endImage writeLow writeHigh readTail read64 read80 cr ext prior0 prior8 prior16 prior24 countRead priorState64 stateR64 stateW64 old64x0 old64x8 old64x24
  let a0 := roll t ([169,170,171,172,173] : List (Fin 231))
  have check : ∀ y : Cpu, y = roll t ([169,170,171,172,173] : List (Fin 231)) →
      Located b t ([169,170,171,172,173] : List (Fin 231)) ∧
      trace t ([169,170,171,172,173] : List (Fin 231)) = (([169,170,171,172,173] : List (Fin 231)).map (event b (ptr s) (frame s) (arg s) (dst s) (receipt s) q c)) ∧
      (∀ o ∈ (([169,170,171,172,173] : List (Fin 231)).map (event b (ptr s) (frame s) (arg s) (dst s) (receipt s) q c)), permits r o) ∧
      y.mem = (publish s q c (writing q c h).header t.mem) ∧
      y.rip = b+764 ∧ y.regs.rsp = frame s ∧ y.ms = none ∧ kept s y ∧
      y.regs.rbx = t.regs.rbx ∧ y.regs.rbp = t.regs.rbp ∧ y.regs.r13 = t.regs.r13 ∧ y.regs.r14 = t.regs.r14 ∧ y.regs.r15 = t.regs.r15 ∧ y.regs.rax = (buffers s).pos q c := by as_aux_lemma =>
    intro y hy
    simp (config := { implicitDefEqProofs := false }) [hy,code,event,traceAt,trace,Located,roll,Control,registers,kept,
      BitVec.lt_def,BitVec.le_def,word,ptr,dst,receipt,arg,buffers,Addresses.stream,Addresses.pos,Addresses.connection,location,
      Edge.src,Edge.dst,resume,BitVec.ofNat_add,BitVec.add_assoc,
      answer,opened,granted,resetCursor,finCursor,afterWrite,Cursor.pos,Cursor.room,read,write,ret,link,
      effect,again,load,store,callEffect,permits,offsets,Cpu.setReg,Regs.set,Regs.get,
      Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,
      OnStreamClose.X86_64.logic_e,OnStreamClose.X86_64.logic_ne,OnStreamClose.X86_64.eqFlag,
      OnStreamClose.X86_64.neFlag,ShellSize.X86_64.trunc_quad,Handle.X86_64.shift,Slot.X86_64.advanced,
      OnStreamClose.X86_64.zero,Cpu.push,Cpu.writeMem,Cpu.getXmm,instructions,sites,BitVec.ofNat_toNat,mask80,ne80,trunc80,d80,
      conn,stream,pos,limit,addr,state,flags,wire,start,pc,sp,live,k1,k2,k3,k4,k5,im,canon,ok1,ok2,ext,difference,dest,published,nextImage,midImage,endImage,writeLow,writeHigh,readTail,read64,read80,cr,ext,prior0,prior8,prior16,prior24,countRead,priorState64,stateR64,stateW64,old64x0,old64x8,old64x24]
  obtain ⟨loc,tr,perm,eq0,d0⟩ := check a0 rfl
  have lead : Segment r b t ((([169,170,171,172,173] : List (Fin 231)).map (event b (ptr s) (frame s) (arg s) (dst s) (receipt s) q c))) a0 := by
    rw [← tr]
    exact loc.run e.code (tr.symm ▸ perm)
  have mid : ∃ v, Segment r b t (([169,170,171,172,173] : List (Fin 231)).map (event b (ptr s) (frame s) (arg s) (dst s) (receipt s) q c)) v ∧
      v.mem = (publish s q c (writing q c h).header t.mem) ∧
      v.rip = b+764 ∧ v.regs.rsp = frame s ∧ v.ms = none ∧ kept s v ∧
      v.regs.rbx = t.regs.rbx ∧ v.regs.rbp = t.regs.rbp ∧ v.regs.r13 = t.regs.r13 ∧ v.regs.r14 = t.regs.r14 ∧ v.regs.r15 = t.regs.r15 ∧ v.regs.rax = (buffers s).pos q c := ⟨a0,lead,eq0,d0⟩
  obtain ⟨v,first,memV,pcV,spV,liveV,⟨k1V,k2V,k3V,k4V,k5V⟩,connV,streamV,limitV,addrV,stateV,outV⟩ := mid
  simp [BitVec.lt_def,BitVec.le_def,word,ptr,dst,receipt,arg,buffers,Addresses.stream,Addresses.pos,Addresses.connection,location,
      Edge.src,Edge.dst,resume,BitVec.ofNat_add,BitVec.add_assoc,
      answer,opened,granted,resetCursor,finCursor,afterWrite,Cursor.pos,Cursor.room,read,write,ret,link] at memV pcV spV liveV k1V k2V k3V k4V k5V outV connV streamV limitV addrV stateV
  rw [← memV] at prior0 prior8 prior16 prior24 nextImage endImage priorState64 old64x0 old64x8 old64x24
  let y := roll v ([174,175,176,177,178,179] : List (Fin 231))
  have chk := finishPayload (r:=r) (b:=b) (s:=s) (q:=q) v c (ChunkTake.count (take q c h)) pcV spV liveV
    ⟨k1V,k2V,k3V,k4V,k5V⟩ outV (connV.trans conn) (streamV.trans stream) (by simpa [dst,BitVec.add_assoc] using limitV.trans limit)
    (addrV.trans addr) (stateV.trans state) (prior0.trans flags) (prior8.trans wire) (prior24.trans start)
    (prior16.trans ext) (by simpa [buffers,Addresses.stream,word,ptr,BitVec.add_assoc] using priorState64.trans cr) nextImage
    (by simpa [buffers,Addresses.stream,word,ptr,BitVec.add_assoc,write] using endImage)
    (by simpa [buffers,Addresses.stream,word,ptr,BitVec.add_assoc,write,read] using old64x0)
    (by simpa [buffers,Addresses.stream,word,ptr,BitVec.add_assoc,write,read] using old64x8)
    (by simpa [buffers,Addresses.stream,word,ptr,BitVec.add_assoc,write,read] using old64x24)
    countRead canon (by simpa [buffers,Addresses.stream,word,ptr,BitVec.add_assoc] using stateR64)
    (by simpa [buffers,Addresses.stream,word,ptr,BitVec.add_assoc] using stateW64)
  obtain ⟨loc,tr,perm,mem,ctrl⟩ := chk y rfl
  have run : Segment r b v ((([174,175,176,177,178,179] : List (Fin 231)).map (event b (ptr s) (frame s) (arg s) (dst s) (receipt s) q c))) y := by
    rw [← tr]
    exact loc.run e.code (tr.symm ▸ perm)
  refine ⟨y,⟨y,first.append run,rfl⟩,?_,?_,ctrl⟩
  · rw [mem,memV]
    simpa [word,Addresses.stream,Addresses.connection,buffers,BitVec.ofNat_add,BitVec.add_assoc] using stable64
  · rw [mem,memV,modelMove s q _ _ ok rfl]
    simpa [edits,word] using ((publishAgree (g:=c) s q (writing q c h).header agree).word ((buffers s).stream q+64) (c.credit-ChunkTake.count (take q c h)))

end Libp2p.YamuxEmit.X86_64
