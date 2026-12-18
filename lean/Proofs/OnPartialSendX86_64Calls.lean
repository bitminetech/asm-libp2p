import Proofs.OnPartialSendX86_64Cache
namespace Libp2p.OnPartialSend.X86_64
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


def Held (s u : Cpu) := Kept s u

def Calling (s t : Cpu) (pc : Val) :=
  t.rip = pc ∧ t.ms = none ∧ t.regs.rsp = link s ∧ Kept s t

theorem findArgs (e : Boundary r b s q) (d : Live s t (b+141)) (mem : t.mem = cached s q) (p : ptr t = ptr s) (src : arg t = arg s) :
    ∃ u, Part r b s q (findPath) t u ∧ Calling s u (b-23872) ∧ u.mem = searching b s q ∧ ptr u = ptr s ∧ arg u = arg s ∧ out u = frame s+32 := by
  have regs := d.regs
  unfold Kept at regs
  have im := loaded e (allChanges (restStack (cacheSafe s q) q))
  have gl := e.linkW
  have ca : canonical (b-23872#64) = true := e.cFind
  simp [BitVec.sub_eq_add_neg] at ca
  simp [indexed,word,read,write,ptr,arg,out,link,BitVec.add_assoc] at p src im gl
  let path := findPath
  have test : Located b t path ∧
      trace t path = path.map (event b s q) ∧
      (∀ o ∈ path.map (event b s q), permits r o) ∧
      Calling s (roll t path) (b-23872) ∧ (roll t path).mem = searching b s q ∧ ptr (roll t path) = ptr s ∧ arg (roll t path) = arg s ∧ out (roll t path) = frame s+32 := by
    simp [path,findPath,Calling,d.pc,d.running,d.sp,mem,ptr,arg,out,link,word,regs,
      p,src,im,gl,searching,ca,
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
  rw [← show trace t (findPath) = _ from tr]
  exact loc.run e.code (tr.symm ▸ ok)

theorem findCall (e : Boundary r b s q) (d : Live s t (b+141)) (mem : t.mem = cached s q) (p : ptr t = ptr s) (src : arg t = arg s) :
    ∃ u, Part r b s q findPath t u ∧ Held s u ∧
      AtCall s u (b-23872) (b+151) (ptr s) (arg s) (searching b s q) ∧ out u = frame s+32 := by
  obtain ⟨u,part,h,memory,state,input,outEq⟩ := findArgs e d mem p src
  have back : ret u = b+151 := by
    rw [ret,memory,h.2.2.1]
    exact stored _ _ _
  have ctr : u.mxcsr = s.mxcsr := h.2.2.2.2.2.2.2.2.2.2.2.2.1
  exact ⟨u,part,h.2.2.2,⟨h.1,h.2.1,h.2.2.1,back,state,input,memory,ctr⟩,outEq⟩


end Libp2p.OnPartialSend.X86_64
