import Proofs.OnPartialScoreX86_64Body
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


theorem comparePeer (e : Boundary r b s q) (d : Live s t (b+74)) (mem : t.mem = saved s) (p : ptr t = ptr s) (src : arg t = arg s) (ix : t.regs.rdx = peer q) (hh : t.regs.rcx = expected q) (arow : t.regs.rax = peerAddr (ptr s) q) (hv : read (saved s) (peerAddr (ptr s) q) = q.header (row q)) (gr : r.read (peerAddr (ptr s) q) 8) :
    ∃ u, Part r b s q (cmpPath) t u ∧ Live s u (if q.header (row q) = expected q then b+79 else b+153) ∧ u.mem = saved s ∧ ptr u = ptr s ∧ arg u = arg s ∧ u.regs.rdx = peer q := by
  have regs := d.regs
  unfold Kept at regs
  have im := localImage e (savedAll s)
  have ca : canonical (b+153#64) = true := e.cQuit
  simp [word,read,write,ptr,arg,out,link,BitVec.add_assoc] at im p src ix hh arow hv gr ca
  let path := cmpPath
  have test : Located b t path ∧
      trace t path = path.map (event b s q) ∧
      (∀ o ∈ path.map (event b s q), permits r o) ∧
      Live s (roll t path) (if q.header (row q) = expected q then b+79 else b+153) ∧ (roll t path).mem = saved s ∧ ptr (roll t path) = ptr s ∧ arg (roll t path) = arg s ∧ (roll t path).regs.rdx = peer q := by
    by_cases hz : q.header (row q) = expected q <;> simp [path,cmpPath,live_iff,d.pc,d.running,d.sp,mem,ptr,arg,out,link,word,regs,
      im,p,src,ix,hh,arow,hv,gr,ca,hz,OnStreamClose.X86_64.neFlag,show ∀ x : Word, x = q.header (row q) ↔ q.header (row q) = x from fun x => eq_comm,
      event,trace,Located,roll,effect,Kept,load,store,callEffect,permits,
      observationAt,instructions,sites,offsets,OnStreamClose.X86_64.branch,OnStreamClose.X86_64.cmp,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
      Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,ret,read,write,BitVec.add_assoc,e.codeImage,e.entry,e.live,
      OnStreamClose.X86_64.logic_ne,OnStreamClose.X86_64.logic_e,ShellSize.X86_64.trunc_quad,
      Handle.X86_64.shift,Slot.X86_64.advanced,ShellSize.X86_64.multiplied,ptr,arg,out,link,word]
  obtain ⟨loc,tr,ok,rest⟩ := test
  refine ⟨roll t path,?_,rest⟩
  unfold Part
  rw [← show trace t (cmpPath) = _ from tr]
  exact loc.run e.code (tr.symm ▸ ok)


end Libp2p.OnPartialScore.X86_64
