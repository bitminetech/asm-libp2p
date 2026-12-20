import Proofs.RpcPartialX86_64Invoke0
import Models.RpcPartialX86_64Find
import Proofs.TopicFindX86_64Equal
import Proofs.RpcPartialBytes

namespace Libp2p.RpcPartial.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)

variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false

private theorem endsAt {rights : TopicFind.X86_64.Rights} {base stop : Val}
    {s t : Cpu} {events : List Observation}
    (run : TopicFind.X86_64.FirstReturn rights base stop s events t) : t.rip = stop := by
  induction run with
  | done _ ret => exact ret
  | next _ _ _ _ _ _ _ ih => exact ih

theorem findCall (e : Boundary rights c s) (env : FindEnvironment rights c s)
    (h : Held c s t) (site : FindSite c t) (f : Fields) (valid : TopicFind.Valid (query c.a.q f))
    (data : TopicFind.DataAt (view t.mem).read64 (view t.mem).read8 c.a.state (c.frame+192) (query c.a.q f)) :
    ∃ u, FindRun rights c f t u ∧ At c s u (c.base+591) ∧
      (view u.mem) = (view t.mem).write64 (c.frame+464) (index c.a.q f) := by
  have entry := env f valid t h.frame h.live site data

  obtain ⟨u,run,_,_,live,sp0,regs,_,memory⟩ := TopicFind.X86_64.call entry
  have raw : u.mem = poke t.mem (c.frame+464) (index c.a.q f) := by
    refine memory.trans ?_
    unfold TopicFind.X86_64.expected
    rw [site.output];rfl
  have frame : Same c s u.mem := by rw [raw];exact Same.writeAt e h.frame (.inl ⟨464,by decide,by decide,by decide,rfl⟩) _

  have same : kept u = kept t := by
    obtain ⟨a,b,d,g,j,k,fs,gs,xm,mx,mm⟩ := regs
    simp only [kept,ScoreMeshLeave.X86_64.saved,a,b,d,g,j,k,fs,gs,xm,mx,mm]
  have sp : u.regs.rsp = c.frame := by rw [sp0,site.stack];bv_omega
  refine ⟨u,⟨entry,site,run⟩,⟨⟨live,frame,same.trans h.keep,?_⟩,(endsAt run).trans site.link,sp⟩,
    by rw [raw,writeView]⟩
  rw [raw,writeView]
  exact Slots.scratch e h.saved 464 (by decide) (by decide) (by decide) _

end Libp2p.RpcPartial.X86_64
