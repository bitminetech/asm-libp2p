import Proofs.OnStreamWriteX86_64IssueQueue
import Proofs.OnStreamWriteX86_64CalleeMemory
namespace Libp2p.OnStreamWrite.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 2600000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}


variable {m n : Mem}
attribute [local instance] AppStream.X86_64.fixedPlacement AppStream.X86_64.fixedStream
open StreamQueue.X86_64 (weaken self)

theorem testStatus (e : Boundary r b s q) (d : Live s t (b+121))
    (h : Stable (Rest s q) (saved s) t.mem) (z : t.regs.rax = StreamQueue.status q.queue) :
    ∃ u, Part r b s q [27,28] t u ∧ Live s u (if StreamQueue.status q.queue = 0 then b+154 else b+126) ∧
      u.mem = t.mem := by
  have im := loaded e (allChanges h)
  have done : canonical (b+154#64) = true := e.c154
  have regs := d.regs
  unfold Kept at regs
  let path : List (Fin 37) := [27,28]
  have test : Located b t path ∧
      trace t path = path.map (event b s q) ∧
      (∀ o ∈ path.map (event b s q), permits r o) ∧
      Live s (roll t path) (if StreamQueue.status q.queue = 0 then b+154 else b+126) ∧ (roll t path).mem = t.mem := by
    by_cases ok : StreamQueue.status q.queue = 0#64 <;>
      simp [path,live_iff,d.pc,d.running,d.sp,regs,im,done,z,ok,event,trace,Located,roll,effect,Kept,load,store,callEffect,permits,
      observationAt,instructions,sites,offsets,OnStreamClose.X86_64.branch,OnStreamClose.X86_64.cmp,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
      Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,ret,read,write,BitVec.add_assoc,e.codeImage,e.entry,e.live,
      OnStreamClose.X86_64.logic_ne,OnStreamClose.X86_64.logic_e,ShellSize.X86_64.trunc_quad]
  obtain ⟨loc,tr,ok,rest⟩ := test
  refine ⟨roll t path,?_,rest⟩
  change Segment _ _ _ (path.map (event b s q)) _
  rw [← tr]
  exact loc.run e.code (tr.symm ▸ ok)

theorem tryQueue (e : Boundary r b s q) (k : Active q) (f : Fits q)
    (d : Live s t (b+93)) (mem : t.mem = marked b s q) (y : SelectArgs s t q) :
    ∃ u, QueueRun r b s q t u ∧ Live s u (if StreamQueue.status q.queue = 0 then b+154 else b+126) ∧
      u.mem = enqueue b s q (marked b s q) ∧ Stable (Rest s q) (saved s) u.mem := by
  obtain ⟨x,issue,args,regs⟩ := issueQueue e d mem k y
  obtain ⟨v,exec,abi,z,out,foot⟩ := StreamQueue.X86_64.verified (e.enqueueEntry k f x args)
  obtain ⟨changes,done⟩ := enqueueEffect e k f args out foot
  obtain ⟨u,test,live,ms⟩ := testStatus e (resumeLive args regs abi) changes z
  refine ⟨u,?_,live,ms.trans done,?_⟩
  · rw [QueueRun,if_pos ⟨k,f⟩]
    exact ⟨x,v,issue,e.enqueueEntry k f _ args,enqueueTrace e k f args,exec,test⟩
  rw [ms]; exact changes


end Libp2p.OnStreamWrite.X86_64
