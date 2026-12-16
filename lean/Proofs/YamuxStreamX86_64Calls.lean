import Proofs.YamuxStreamX86_64Reads
namespace Libp2p.YamuxStream.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 5200000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}


variable {m n : Mem}
open StreamQueue.X86_64 (weaken self)

theorem readArg (e : Boundary r b s q) (h : Stable (Rest s q) (saved s) m)
    (i : Nat) (hi : i+8 ≤ 24) :
    read m (arg s+word i) = read s.mem (arg s+word i) :=
  (allChanges h).read (fun _ a g => (e.separate _ g).2.1 (sub i hi a))


def Calling (s t : Cpu) (pc : Val) :=
  t.rip = pc ∧ t.ms = none ∧ t.regs.rsp = link s ∧ Kept s t

theorem switchedRest (b : Word) (s : Cpu) (q : Request) :
    Stable (Rest s q) (saved s) (switched b s q) :=
  wrote (foundRest b s q) (fun _ a => .inr (.inr (.inl (innerWord s 16 (by decide) a))))
theorem incrementedRest (b : Word) (s : Cpu) (q : Request) :
    Stable (Rest s q) (saved s) (incremented b s q) :=
  wrote (foundRest b s q) (fun _ a => .inr (.inr (.inl (innerWord s 32 (by decide) a))))
theorem requestedRest (b : Word) (s : Cpu) (q : Request) :
    Stable (Rest s q) (saved s) (requested b s q) :=
  wrote (incrementedRest b s q) (fun _ a => .inr (.inr (.inl (innerWord s 0 (by decide) a))))

theorem linkedRest (h : Stable (Rest s q) (saved s) m) (back : Word) :
    Stable (Rest s q) (saved s) (write m (link s) back) :=
  wrote h (fun _ h => .inr (.inl h))

theorem creatingRest (b : Word) (s : Cpu) (q : Request) :
    Stable (Rest s q) (saved s) (creating b s q) :=
  linkedRest (requestedRest b s q) (b+206)

theorem againRest (b : Word) (s : Cpu) (q : Request) :
    Stable (Rest s q) (saved s) (again b s q) :=
  linkedRest (switchedRest b s q) (b+119)

theorem otherArgs (e : Boundary r b s q) (d : Live s t (b+96)) (mem : t.mem = found b s q) (o : out t = out s) :
    ∃ u, Part r b s q (otherPath) t u ∧ Calling s u (b-976) ∧ u.mem = again b s q ∧ ptr u = (ptr s) ∧ arg u = (frame s+24) ∧ out u = out s := by
  have regs := d.regs
  unfold Kept at regs
  have st := foundRest b s q
  have im := loaded e (allChanges st)
  have g40 := (e.stack 40 (by decide)).2
  have st1 := switchedRest b s q
  have im1 := loaded e (allChanges st1)
  have g0 := (e.stack 0 (by decide)).1
  have x := keep0 e st1
  have gl := e.linkW
  have canon := e.cFind
  simp [BitVec.sub_eq_add_neg] at canon
  simp [switched,word,read,write,ptr,arg,out,link,BitVec.add_assoc] at im o g40 im1 g0 x gl
  let path := otherPath
  have test : Located b t path ∧
      trace t path = path.map (event b s q) ∧
      (∀ o ∈ path.map (event b s q), permits r o) ∧
      Calling s (roll t path) (b-976) ∧ (roll t path).mem = again b s q ∧ ptr (roll t path) = (ptr s) ∧ arg (roll t path) = (frame s+24) ∧ out (roll t path) = out s := by
    simp [path,otherPath,Calling,d.pc,d.running,d.sp,mem,ptr,arg,out,link,word,regs,
      im,o,g40,im1,g0,x,gl,switched,canon,again,
      event,trace,Located,roll,effect,Kept,load,store,callEffect,permits,
      observationAt,instructions,sites,offsets,OnStreamClose.X86_64.branch,OnStreamClose.X86_64.cmp,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
      Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,ret,read,write,BitVec.add_assoc,e.codeImage,e.entry,e.live,
      OnStreamClose.X86_64.logic_ne,OnStreamClose.X86_64.logic_e,ShellSize.X86_64.trunc_quad]
    all_goals try simp [BitVec.sub_eq_add_neg,canon]
  obtain ⟨loc,tr,ok,rest⟩ := test
  refine ⟨roll t path,?_,rest⟩
  unfold Part
  rw [← show trace t (otherPath) = _ from tr]
  exact loc.run e.code (tr.symm ▸ ok)

theorem otherCall (e : Boundary r b s q) (d : Live s t (b+96)) (mem : t.mem = found b s q) (o : out t = out s) :
    ∃ u, Part r b s q otherPath t u ∧ Held s u ∧
      AtCall s u (b-976) (b+119) (ptr s) (frame s+24) (again b s q) ∧ out u = out s := by
  obtain ⟨u,part,h,memory,state,input,outEq⟩ := otherArgs e d mem o
  have back : ret u = b+119 := by
    rw [ret,memory,h.2.2.1]
    exact stored _ _ _
  exact ⟨u,part,h.2.2.2,⟨h.1,h.2.1,h.2.2.1,back,state,input,memory⟩,outEq⟩

theorem makeArgs (e : Boundary r b s q) (d : Live s t (b+170)) (mem : t.mem = found b s q) (o : out t = out s)
    (val : t.regs.rax = q.backlog) :
    ∃ u, Part r b s q (makePath) t u ∧ Calling s u (b-8208) ∧ u.mem = creating b s q ∧ ptr u = (ptr s) ∧ arg u = (frame s+24) ∧ out u = out s := by
  have regs := d.regs
  unfold Kept at regs
  have st := foundRest b s q
  have im := loaded e (allChanges st)
  have g56 := (e.stack 56 (by decide)).2
  have st1 := incrementedRest b s q
  have im1 := loaded e (allChanges st1)
  have g0 := (e.stack 0 (by decide)).1
  have x := keep0 e st1
  have g8 := (e.stack 8 (by decide)).1
  have g24 := (e.stack 24 (by decide)).2
  have im2 := loaded e (allChanges (requestedRest b s q))
  have y := keep8 e st1
  have addr := readArg e st1 0 (by decide)
  simp only [show word 0 = 0#64 from rfl,BitVec.add_zero] at addr
  have owner := addr.trans e.fields.connection
  have gr := e.flagsR
  have gl := e.linkW
  have canon := e.cNew
  simp [BitVec.sub_eq_add_neg] at canon
  simp [requested,incremented,word,read,write,ptr,arg,out,link,BitVec.add_assoc] at im o val g56 im1 g0 x g8 g24 im2 y owner gr gl
  let path := makePath
  have test : Located b t path ∧
      trace t path = path.map (event b s q) ∧
      (∀ o ∈ path.map (event b s q), permits r o) ∧
      Calling s (roll t path) (b-8208) ∧ (roll t path).mem = creating b s q ∧ ptr (roll t path) = (ptr s) ∧ arg (roll t path) = (frame s+24) ∧ out (roll t path) = out s := by
    simp [path,makePath,Calling,d.pc,d.running,d.sp,mem,ptr,arg,out,link,word,regs,
      im,o,val,g56,im1,g0,x,g8,g24,im2,y,owner,gr,gl,requested,incremented,canon,creating,
      event,trace,Located,roll,effect,Kept,load,store,callEffect,permits,
      observationAt,instructions,sites,offsets,OnStreamClose.X86_64.branch,OnStreamClose.X86_64.cmp,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
      Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,ret,read,write,BitVec.add_assoc,e.codeImage,e.entry,e.live,
      OnStreamClose.X86_64.logic_ne,OnStreamClose.X86_64.logic_e,ShellSize.X86_64.trunc_quad]
    all_goals try simp [BitVec.sub_eq_add_neg,canon]
  obtain ⟨loc,tr,ok,rest⟩ := test
  refine ⟨roll t path,?_,rest⟩
  unfold Part
  rw [← show trace t (makePath) = _ from tr]
  exact loc.run e.code (tr.symm ▸ ok)

theorem makeCall (e : Boundary r b s q) (d : Live s t (b+170)) (mem : t.mem = found b s q) (o : out t = out s)
    (val : t.regs.rax = q.backlog) :
    ∃ u, Part r b s q makePath t u ∧ Held s u ∧
      AtCall s u (b-8208) (b+206) (ptr s) (frame s+24) (creating b s q) ∧ out u = out s := by
  obtain ⟨u,part,h,memory,state,input,outEq⟩ := makeArgs e d mem o val
  have back : ret u = b+206 := by
    rw [ret,memory,h.2.2.1]
    exact stored _ _ _
  exact ⟨u,part,h.2.2.2,⟨h.1,h.2.1,h.2.2.1,back,state,input,memory⟩,outEq⟩

theorem resetArgs (e : Boundary r b s q) (d : Live s t (b+253)) (mem : t.mem = m) (st : Stable (Rest s q) (saved s) m)
    (co : read m (frame s+48) = ptr s+conn q) :
    ∃ u, Part r b s q (resetPath) t u ∧ Calling s u (b-896) ∧ u.mem = resetting b s m ∧ ptr u = (ptr s+conn q+1632) ∧ arg u = (frame s+32) := by
  have regs := d.regs
  unfold Kept at regs
  have im := loaded e (allChanges st)
  have g48 := (e.stack 48 (by decide)).1
  have gl := e.linkW
  have canon := e.cRst
  simp [BitVec.sub_eq_add_neg] at canon
  simp [word,read,write,ptr,arg,out,link,BitVec.add_assoc] at im co g48 gl
  let path := resetPath
  have test : Located b t path ∧
      trace t path = path.map (event b s q) ∧
      (∀ o ∈ path.map (event b s q), permits r o) ∧
      Calling s (roll t path) (b-896) ∧ (roll t path).mem = resetting b s m ∧ ptr (roll t path) = (ptr s+conn q+1632) ∧ arg (roll t path) = (frame s+32) := by
    simp [path,resetPath,Calling,d.pc,d.running,d.sp,mem,ptr,arg,out,link,word,regs,
      im,co,g48,gl,canon,resetting,
      event,trace,Located,roll,effect,Kept,load,store,callEffect,permits,
      observationAt,instructions,sites,offsets,OnStreamClose.X86_64.branch,OnStreamClose.X86_64.cmp,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
      Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,ret,read,write,BitVec.add_assoc,e.codeImage,e.entry,e.live,
      OnStreamClose.X86_64.logic_ne,OnStreamClose.X86_64.logic_e,ShellSize.X86_64.trunc_quad]
    all_goals try simp [BitVec.sub_eq_add_neg,canon]
  obtain ⟨loc,tr,ok,rest⟩ := test
  refine ⟨roll t path,?_,rest⟩
  unfold Part
  rw [← show trace t (resetPath) = _ from tr]
  exact loc.run e.code (tr.symm ▸ ok)

theorem resetCall (e : Boundary r b s q) (d : Live s t (b+253)) (mem : t.mem = m) (st : Stable (Rest s q) (saved s) m)
    (co : read m (frame s+48) = ptr s+conn q) :
    ∃ u, Part r b s q resetPath t u ∧ Held s u ∧
      AtCall s u (b-896) (b+275) (ptr s+conn q+1632) (frame s+32) (resetting b s m) := by
  obtain ⟨u,part,h,memory,state,input⟩ := resetArgs e d mem st co
  have back : ret u = b+275 := by
    rw [ret,memory,h.2.2.1]
    exact stored _ _ _
  exact ⟨u,part,h.2.2.2,⟨h.1,h.2.1,h.2.2.1,back,state,input,memory⟩⟩

end Libp2p.YamuxStream.X86_64
