import Proofs.OnPartialScoreX86_64Address
namespace Libp2p.OnPartialScore.X86_64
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


def loadPath : List (Fin 36) := [12, 13, 14]
def cmpPath : List (Fin 36) := [15, 16]
theorem readPeer (e : Boundary r b s q) (d : Live s t (b+57)) (mem : t.mem = saved s) (p : ptr t = ptr s) (src : arg t = arg s) (ix : t.regs.rdx = peer q) (hh : t.regs.rcx = q.handle) (arow : t.regs.rax = peerAddr (ptr s) q) :
    ∃ u, Part r b s q (loadPath) t u ∧ Live s u (b+74) ∧ u.mem = saved s ∧ ptr u = ptr s ∧ arg u = arg s ∧ u.regs.rdx = peer q ∧ u.regs.rcx = expected q ∧ u.regs.rax = peerAddr (ptr s) q := by
  have regs := d.regs
  unfold Kept at regs
  have im := localImage e (savedAll s)
  simp [word,read,write,ptr,arg,out,link,BitVec.add_assoc] at im p src ix hh arow
  let path := loadPath
  have test : Located b t path ∧
      trace t path = path.map (event b s q) ∧
      (∀ o ∈ path.map (event b s q), permits r o) ∧
      Live s (roll t path) (b+74) ∧ (roll t path).mem = saved s ∧ ptr (roll t path) = ptr s ∧ arg (roll t path) = arg s ∧ (roll t path).regs.rdx = peer q ∧ (roll t path).regs.rcx = expected q ∧ (roll t path).regs.rax = peerAddr (ptr s) q := by
    simp [path,loadPath,live_iff,d.pc,d.running,d.sp,mem,ptr,arg,out,link,word,regs,
      im,p,src,ix,hh,arow,expected,
      event,trace,Located,roll,effect,Kept,load,store,callEffect,permits,
      observationAt,instructions,sites,offsets,OnStreamClose.X86_64.branch,OnStreamClose.X86_64.cmp,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
      Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,ret,read,write,BitVec.add_assoc,e.codeImage,e.entry,e.live,
      OnStreamClose.X86_64.logic_ne,OnStreamClose.X86_64.logic_e,ShellSize.X86_64.trunc_quad,
      Handle.X86_64.shift,Slot.X86_64.advanced,ShellSize.X86_64.multiplied,ptr,arg,out,link,word]
  obtain ⟨loc,tr,ok,rest⟩ := test
  refine ⟨roll t path,?_,rest⟩
  unfold Part
  rw [← show trace t (loadPath) = _ from tr]
  exact loc.run e.code (tr.symm ▸ ok)


end Libp2p.OnPartialScore.X86_64
