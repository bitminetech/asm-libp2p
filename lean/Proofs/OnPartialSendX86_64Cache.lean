import Proofs.OnPartialSendX86_64Flags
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


theorem cachePeer (e : Boundary r b s q) (d : Live s t (b+121)) (mem : t.mem = staged s) (p : ptr t = ptr s) (src : arg t = arg s) (ix : t.regs.rdx = peer q) (slot : t.regs.rax = slotOffset q) :
    ∃ u, Part r b s q (cachePath) t u ∧ Live s u (if msg q = 0 then b+219 else b+141) ∧ u.mem = cached s q ∧ ptr u = ptr s ∧ arg u = arg s := by
  have regs := d.regs
  unfold Kept at regs
  have im := localImage e (stagedAll s)
  have st1 := allChanges (restStack (indexedSafe s q) q)
  have st2 := allChanges (restStack (cacheSafe s q) q)
  have im1 := loaded e st1
  have im2 := loaded e st2
  have msgLen := messageValue e (scratchWrites (cacheSafe s q))
  have w0 := (e.stack 24 (by decide)).2
  have w1 := (e.stack 40 (by decide)).2
  have ca : canonical (b+219#64) = true := e.cMeta
  have rd := e.decisionR

  simp [cached,indexed,word,read,write,ptr,arg,out,link,BitVec.add_assoc] at im im1 im2 msgLen w0 w1 p src ix slot ca rd
  let path := cachePath
  have test : Located b t path ∧
      trace t path = path.map (event b s q) ∧
      (∀ o ∈ path.map (event b s q), permits r o) ∧
      Live s (roll t path) (if msg q = 0 then b+219 else b+141) ∧ (roll t path).mem = cached s q ∧ ptr (roll t path) = ptr s ∧ arg (roll t path) = arg s := by
    by_cases hz : msg q = 0#64 <;> simp [path,cachePath,live_iff,d.pc,d.running,d.sp,mem,ptr,arg,out,link,word,regs,
      im,im1,im2,msgLen,w0,w1,p,src,ix,slot,ca,rd,hz,cached,indexed,
      event,trace,Located,roll,effect,Kept,load,store,callEffect,permits,
      observationAt,instructions,sites,offsets,OnStreamClose.X86_64.branch,OnStreamClose.X86_64.cmp,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
      Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,ret,read,write,BitVec.add_assoc,e.codeImage,e.entry,e.live,
      OnStreamClose.X86_64.logic_ne,OnStreamClose.X86_64.logic_e,ShellSize.X86_64.trunc_quad,
      Handle.X86_64.shift,Slot.X86_64.advanced,ShellSize.X86_64.multiplied,ptr,arg,out,link,word,OnStreamClose.X86_64.eqFlag,OnStreamClose.X86_64.neFlag]
  obtain ⟨loc,tr,ok,rest⟩ := test
  refine ⟨roll t path,?_,rest⟩
  unfold Part
  rw [← show trace t (cachePath) = _ from tr]
  exact loc.run e.code (tr.symm ▸ ok)


end Libp2p.OnPartialSend.X86_64
