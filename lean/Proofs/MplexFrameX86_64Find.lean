import Proofs.MplexFrameX86_64Setup
import Models.MplexFrameX86_64Find
import Proofs.MuxFindX86_64Equal
import Proofs.MuxFindX86_64Call

set_option maxRecDepth 100000
set_option maxHeartbeats 220000000
namespace Libp2p.MplexFrame.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)

variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false

theorem searchEnd {rights : MuxFind.X86_64.Rights} {base stop : Val} {s t : Cpu} {events : List Observation}
    (run : MuxFind.X86_64.FirstReturn rights base stop s events t) : t.rip = stop := by
  induction run with
  | done _ ret => exact ret
  | next _ _ _ _ _ _ _ ih => exact ih


theorem invokeFind (e : Boundary rights c s) (env : FindEnvironment rights c s)
    (h : Held c s t) (site : FindSite c t)
    (prev : preparedState c.a (view s.mem) (project c.a (view t.mem)))
    (data : QueryData c.a c.frame (view t.mem)) :
    ∃ u, FindRun rights c t u ∧ At c s u (c.base+186) ∧
      (view u.mem) = (view t.mem).write64 (c.frame+88) (lookup c.a.q) := by
  have entry := env t h.frame h.live site prev data

  obtain ⟨u,run,bound,_,live,stack,abi,_,mem⟩ := MuxFind.X86_64.call entry
  unfold MuxFind.X86_64.expected at mem
  rw [site.output] at mem
  have raw : u.mem = poke t.mem (c.frame+88) (lookup c.a.q) := mem
  have frame : Same c s u.mem := by rw [raw];exact Same.writeAt e h.frame (.inl ⟨88,by decide,by decide,by decide,rfl⟩) _
  have same : kept u = kept t := by
    obtain ⟨bx,bp,r12,r13,r14,r15,_,fs,gs,xm,mx,mm⟩ := abi
    simp only [kept,ScoreMeshLeave.X86_64.saved,bx,bp,r12,r13,r14,r15,fs,gs,xm,mx,mm]
  have sp : u.regs.rsp = c.frame := by rw [stack,site.stack];bv_omega
  refine ⟨u,⟨entry,site,data,run,bound⟩,⟨⟨live,frame,same.trans h.keep,?_⟩,(searchEnd run).trans site.link,sp⟩,
    by rw [raw,writeView]⟩
  rw [raw,writeView]
  exact Slots.scratch e h.saved 88 (by decide) (by decide) (by decide) _


end Libp2p.MplexFrame.X86_64
