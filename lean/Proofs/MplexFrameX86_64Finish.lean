import Proofs.MplexFrameX86_64Invoke1
import Models.MplexFrameX86_64Finish
import Proofs.MuxEndFrameX86_64Equal

namespace Libp2p.MplexFrame.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)

variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false


theorem invokeFinish (e : Boundary rights c s) {before : States c.a} (env : FinishEnvironment rights c s before)
    (h : Held c s t) (site : FinishFrameSite c t)
    (prev : before (project c.a (view t.mem)))
    (data : EndPacket c.a.q.finish c.frame (view t.mem)) :
    ∃ u, FinishRun rights c t u ∧ At c s u (c.base+940) ∧
      finishState c c.a.q.finish before (project c.a (view u.mem)) := by
  obtain ⟨entry,inside⟩ := env t h.frame h.live site prev data
  obtain ⟨u,run,abi,_,mem,foot⟩ := MuxEndFrame.X86_64.verified entry
  obtain ⟨w,_,det,bound⟩ := MuxEndFrame.X86_64.equal.termination _ _ _ _ entry
  cases (det _ run).symm
  have sub (x : Word) (no : ¬c.owned x) : ¬MuxEndFrame.X86_64.owned t c.a.q.finish x :=
    fun hx => no ((inside x hx).imp_left nestedStack)

  obtain ⟨regs,pc,stack,live⟩ := abi
  have frame : Same c s u.mem := fun x no => (foot x (sub x no)).trans (h.frame x no)
  have unchanged : Beyond c (view t.mem) (view u.mem) := fun x no => foot x (fun hx => no (inside x hx))
  have same : kept u = kept t := by
    obtain ⟨bx,bp,r12,r13,r14,r15,fs,gs,xm,mx,mm⟩ := regs
    simp only [kept,ScoreMeshLeave.X86_64.saved,bx,bp,r12,r13,r14,r15,fs,gs,xm,mx,mm]
  have sp : u.regs.rsp = c.frame := by rw [stack,site.stack];bv_omega

  refine ⟨u,⟨entry,site,data,run,bound⟩,⟨⟨live,frame,same.trans h.keep,h.saved.keep e unchanged⟩,pc.trans site.link,sp⟩,t,prev,site,data,?_⟩
  rw [mem]
  all_goals rfl

end Libp2p.MplexFrame.X86_64
