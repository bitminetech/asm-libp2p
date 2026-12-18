import Proofs.GSIDontWantX86_64Return
namespace Libp2p.GSIDontWant.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}


variable {m n : Mem}
open StreamQueue.X86_64 (weaken self)


variable {cur cell count : Word} {x : Entry} {n : Nat}
theorem innerWord {v : Word} (s : Cpu) (i : Nat) (h : i+8 ≤ 56)
    (ha : Region (frame s+word (16 + i)) 8 v) : Region (frame s+16) 56 v := by
  rw [word,BitVec.ofNat_add,← BitVec.add_assoc] at ha
  exact sub i h ha

theorem editsSlot (s : Cpu) (q : Request) (v : Word) (h : Region (arg s+48+40) 8 v) :
    edits s q v := .inr (.inl (sub 40 (by decide) h))

theorem savedAfter (s : Cpu) (q : Request) (cur : Word) (n : Nat) (cell : Word) (m : Mem) :
    Stable (edits s q) (spilled s cur n cell m) (passed b s cur n cell m) :=
  wrote (wrote (self _ _) (p:=arg s+48+40) (v:=cur) (editsSlot s q)) (p:=link s) (v:=b+170) (fun _ h => .inr (.inr (.inl h)))

theorem retained {n' : Mem} (e : Boundary r b s q) (st : Stable (edits s q) m n')
    (j : Nat) (hj : j+8 ≤ 72) :
    read n' (frame s+word j) = read m (frame s+word j) := by
  exact st.read (fun _ h k => e.reserved _ (sub j hj h) k)

theorem spill1 (_cur : Word) (n : Nat) (_cell : Word) (st : Stable (Rest s q) (saved s) m) :
    Stable (Rest s q) (saved s) (write m (frame s+16) (word n)) :=
  wrote st (p:=frame s+16) (v:=(word n)) (fun _ h => .inl (innerWord s 0 (by decide) h))

theorem spill2 (cur : Word) (n : Nat) (cell : Word) (st : Stable (Rest s q) (saved s) m) :
    Stable (Rest s q) (saved s) (write (write m (frame s+16) (word n)) (frame s+24) cur) :=
  wrote (spill1 cur n cell st) (p:=frame s+24) (v:=cur) (fun _ h => .inl (innerWord s 8 (by decide) h))

theorem spill3 (cur : Word) (n : Nat) (cell : Word) (st : Stable (Rest s q) (saved s) m) :
    Stable (Rest s q) (saved s) (write (write (write m (frame s+16) (word n)) (frame s+24) cur) (frame s+32) cell) :=
  wrote (spill2 cur n cell st) (p:=frame s+32) (v:=cell) (fun _ h => .inl (innerWord s 16 (by decide) h))

theorem submittedSafe (b : Word) (cur : Word) (n : Nat) (cell : Word)
    (st : Stable (Rest s q) (saved s) m) :
    Stable (Rest s q) (saved s) (passed b s cur n cell m) :=
  chain (spill3 cur n cell st) (weaken (savedAfter s q cur n cell m) (fun _ h => .inr h))

def Held (s u : Cpu) := Kept s u

def Calling (s t : Cpu) (pc : Val) :=
  t.rip = pc ∧ t.ms = none ∧ t.regs.rsp = link s ∧ Kept s t

theorem sendArgs (e : Boundary r b s q) (d : Live s t (b+142)) (mem : t.mem = m) (st : Stable (Rest s q) (saved s) m) (p : ptr t = ptr s) (src : arg t = arg s) (num : t.regs.rdx = word n) (ix : t.regs.rcx = cur) (loc : t.regs.r8 = cell) :
    ∃ u, Part r b s cur cell (sendPath) t u ∧ Calling s u (b-73680) ∧ u.mem = passed b s cur n cell m ∧ ptr u = ptr s ∧ arg u = arg s+48 := by
  have regs := d.regs
  unfold Kept at regs
  have im := loaded e (allChanges st)
  have s1 := spill1 cur n cell st
  have im1 := loaded e (allChanges s1)
  have w0 := (e.stack 16 (by decide)).2
  have s2 := spill2 cur n cell st
  have im2 := loaded e (allChanges s2)
  have w1 := (e.stack 24 (by decide)).2
  have s3 := spill3 cur n cell st
  have im3 := loaded e (allChanges s3)
  have w2 := (e.stack 32 (by decide)).2
  have dest := e.destW
  have s4 : Stable (Rest s q) (saved s) (prepared s cur n cell m) :=
    wrote s3 (p:=arg s+48+40) (v:=cur) (fun _ h => .inr (editsSlot s q _ h))
  have im4 := loaded e (allChanges s4)
  have gl := e.linkW
  have ca := e.cSend
  simp [BitVec.sub_eq_add_neg] at ca

  simp [prepared,spilled,word,read,write,ptr,arg,out,link,BitVec.add_assoc] at im p src num ix loc im1 w0 im2 w1 im3 w2 dest im4 gl
  let path := sendPath
  have test : Located b t path ∧
      trace t path = path.map (event b s cur cell) ∧
      (∀ o ∈ path.map (event b s cur cell), permits r o) ∧
      Calling s (roll t path) (b-73680) ∧ (roll t path).mem = passed b s cur n cell m ∧ ptr (roll t path) = ptr s ∧ arg (roll t path) = arg s+48 := by
    simp [path,sendPath,Calling,d.pc,d.running,d.sp,mem,ptr,arg,out,link,word,regs,
      im,p,src,num,ix,loc,im1,w0,im2,w1,im3,w2,dest,im4,gl,passed,prepared,spilled,ca,
      event,trace,Located,roll,effect,Kept,load,store,callEffect,permits,
      observationAt,instructions,sites,offsets,OnStreamClose.X86_64.branch,OnStreamClose.X86_64.cmp,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
      Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,ret,read,write,BitVec.add_assoc,e.codeImage,e.entry,e.live,
      OnStreamClose.X86_64.logic_ne,OnStreamClose.X86_64.logic_e,ShellSize.X86_64.trunc_quad,
      Handle.X86_64.shift,Slot.X86_64.advanced,ShellSize.X86_64.multiplied,ptr,arg,out,link,word,OnStreamClose.X86_64.eqFlag,OnStreamClose.X86_64.neFlag]
    all_goals try simp [BitVec.sub_eq_add_neg,ca]
  obtain ⟨loc,tr,ok,rest⟩ := test
  refine ⟨roll t path,?_,rest⟩
  unfold Part
  rw [← show trace t (sendPath) = _ from tr]
  exact loc.run e.code (tr.symm ▸ ok)


end Libp2p.GSIDontWant.X86_64
