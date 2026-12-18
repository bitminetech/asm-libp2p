import Proofs.GSIDontWantX86_64Select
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
def bumpPath : List (Fin 54) := [47,48,49]

theorem bump (e : Boundary r b s q) (d : Live s t (b+194)) (mem : t.mem = m) (st : Stable (Rest s q) (saved s) m) (p : ptr t = ptr s) (src : arg t = arg s) (num : t.regs.rdx = count) (ix : t.regs.rcx = cur) (loc : t.regs.r8 = cell) :
    ∃ u, Part r b s cur cell (bumpPath) t u ∧ Live s u (b+209) ∧ u.mem = m ∧ ptr u = ptr s ∧ arg u = arg s ∧ u.regs.rdx = count-1 ∧ u.regs.rcx = cur+184 ∧ u.regs.r8 = cell+q.stride := by
  have regs := d.regs
  unfold Kept at regs
  have im := loaded e (allChanges st)
  have gr := (e.strideR)
  have val : read m (arg s+24) = q.stride := (headerRead e st 24 (by decide)).trans e.fields.2.2.2.2.2.2.1

  simp [word,read,write,ptr,arg,out,link,BitVec.add_assoc] at im p src num ix loc val gr
  let path := bumpPath
  have test : Located b t path ∧
      trace t path = path.map (event b s cur cell) ∧
      (∀ o ∈ path.map (event b s cur cell), permits r o) ∧
      Live s (roll t path) (b+209) ∧ (roll t path).mem = m ∧ ptr (roll t path) = ptr s ∧ arg (roll t path) = arg s ∧ (roll t path).regs.rdx = count-1 ∧ (roll t path).regs.rcx = cur+184 ∧ (roll t path).regs.r8 = cell+q.stride := by
    simp [path,bumpPath,live_iff,d.pc,d.running,d.sp,mem,ptr,arg,out,link,word,regs,
      im,p,src,num,ix,loc,val,gr,
      event,trace,Located,roll,effect,Kept,load,store,callEffect,permits,
      observationAt,instructions,sites,offsets,OnStreamClose.X86_64.branch,OnStreamClose.X86_64.cmp,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
      Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,ret,read,write,BitVec.add_assoc,e.codeImage,e.entry,e.live,
      OnStreamClose.X86_64.logic_ne,OnStreamClose.X86_64.logic_e,ShellSize.X86_64.trunc_quad,
      Handle.X86_64.shift,Slot.X86_64.advanced,ShellSize.X86_64.multiplied,ptr,arg,out,link,word,OnStreamClose.X86_64.eqFlag,OnStreamClose.X86_64.neFlag]
  obtain ⟨loc,tr,ok,rest⟩ := test
  refine ⟨roll t path,?_,rest⟩
  unfold Part
  rw [← show trace t (bumpPath) = _ from tr]
  exact loc.run e.code (tr.symm ▸ ok)

theorem backAt (t : Cpu) (pc : t.rip = b+209) (ok : canonical (b+56#64) = true) :
    jumpBack t = t.setRip (b+56) := by
  simp [jumpBack,Cpu.setRipChecked,Cpu.setRip,pc,BitVec.add_assoc,ok]

theorem advance (e : Boundary r b s q) (d : Live s t (b+194)) (mem : t.mem = m) (st : Stable (Rest s q) (saved s) m) (p : ptr t = ptr s) (src : arg t = arg s) (num : t.regs.rdx = count) (ix : t.regs.rcx = cur) (loc : t.regs.r8 = cell) :
    ∃ u, Part r b s cur cell (advancePath) t u ∧ Live s u (b+56) ∧ u.mem = m ∧ ptr u = ptr s ∧ arg u = arg s ∧ u.regs.rdx = count-1 ∧ u.regs.rcx = cur+184 ∧ u.regs.r8 = cell+q.stride := by
  obtain ⟨v,first,h,memory,p,src,num,ix,loc⟩ := bump e d mem st p src num ix loc
  have im := loaded e (allChanges st)
  have one : Located b v [50] := by simp [Located,offsets,h.pc,h.running,memory,im]
  have obs : trace v [50] = [event b s cur cell 50] := by
    simp [trace,observationAt,event,h.pc,offsets,word]
  have last := one.run e.code (by simp [obs,event,permits])
  rw [obs] at last
  have just : roll v [50] = jumpBack v := by rw [roll,roll,effect,if_pos (by decide)]
  rw [just,backAt v h.pc e.cBack] at last
  exact ⟨_,Segment.append first last,⟨rfl,h.running,h.sp,h.regs⟩,memory,p,src,num,ix,loc⟩

theorem restore (e : Boundary r b s q) (d : Live s t (b+214))
    (h : Stable (owned s q) s.mem t.mem) :
    ∃ u, Part r b s 0 0 exitPath t u ∧ Preserved s u ∧ u.regs.rax = 0 ∧ u.mem = t.mem := by
  have im := loaded e h
  have link := h.read (p:=s.regs.rsp) (fun _ a w => (e.separate _ w).2.2 a)
  have canonical := e.canonicalRet
  unfold ret at canonical
  have regs := d.regs
  unfold Kept at regs
  have test : Located b t exitPath ∧
      trace t exitPath = exitPath.map (event b s 0 0) ∧
      (∀ o ∈ exitPath.map (event b s 0 0), permits r o) ∧
      Preserved s (roll t exitPath) ∧ (roll t exitPath).regs.rax = 0 ∧ (roll t exitPath).mem = t.mem := by
    simp [exitPath,Preserved,Kept,d.pc,d.running,d.sp,regs,frame,im,link,canonical,e.returnR,
      OnStreamClose.X86_64.zero,BitVec.sub_add_cancel,
      show s.regs.rsp - 72#64 + 80#64 = s.regs.rsp + 8#64 by bv_omega,
      show Value.trunc .d 0#64 = 0#64 by decide,event,trace,Located,roll,effect,Kept,load,store,callEffect,permits,
      observationAt,instructions,sites,offsets,OnStreamClose.X86_64.branch,OnStreamClose.X86_64.cmp,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
      Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,ret,read,write,BitVec.add_assoc,e.codeImage,e.entry,e.live,
      OnStreamClose.X86_64.logic_ne,OnStreamClose.X86_64.logic_e,ShellSize.X86_64.trunc_quad]
  obtain ⟨loc,tr,ok,rest⟩ := test
  refine ⟨roll t exitPath,?_,rest⟩
  unfold Part
  rw [← tr]
  exact loc.run e.code (tr.symm ▸ ok)

end Libp2p.GSIDontWant.X86_64
