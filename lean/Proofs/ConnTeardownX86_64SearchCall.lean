import Proofs.ConnTeardownX86_64Invoke0
import Proofs.PeerOtherX86_64Equal
import Models.ConnTeardownX86_64Search
import Proofs.ConnTeardownTrail

namespace Libp2p.ConnTeardown.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)

variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false


variable {before : States c.a}

theorem searchEnd {rights : PeerOther.X86_64.Rights} {base stop : Val} {s t : Cpu} {events : List Observation}
    (run : PeerOther.X86_64.FirstReturn rights base stop s events t) : t.rip = stop := by
  induction run with
  | done _ ret => exact ret
  | next _ _ _ _ _ _ _ ih => exact ih

theorem findOther (e : Boundary rights c s) (env : PeerEnvironment rights c s before)
    (main : primary c.a.q) (h : Held c s t) (site : SearchSite c t)
    (prev : detached c before (project c.a (view t.mem)))
    (peer : (view t.mem).read64 (c.frame+64) = c.a.q.peer)
    (exclude : (view t.mem).read64 (c.frame+72) = word (conn c.a.q)) :
    ∃ u, SearchRun rights c t u ∧ At c s u (c.base+590) ∧
      (view u.mem) = (view t.mem).write64 (c.frame+80) (word (alternate c.a.q)) := by
  have entry := env.entry main t h.frame h.live site prev peer exclude
  obtain ⟨u,run,bound,_,live,stack,abi,mem⟩ := PeerOther.X86_64.call entry
  have key : t.mem.readSize .q (c.frame+64) = c.a.q.peer := (readView _ _).trans peer
  rw [site.output,site.request,key] at mem
  have raw : u.mem = poke t.mem (c.frame+80) (word (alternate c.a.q)) := mem
  have frame : Same c s u.mem := by rw [raw];exact Same.writeAt e h.frame (.inl ⟨80,by decide,by decide,by decide,rfl⟩) _
  have same : kept u = kept t := by
    obtain ⟨bx,bp,r12,r13,r14,r15,_,_,fs,gs,xm,mx,mm⟩ := abi
    simp only [kept,ScoreMeshLeave.X86_64.saved,bx,bp,r12,r13,r14,r15,fs,gs,xm,mx,mm]
  have sp : u.regs.rsp = c.frame := by rw [stack,site.stack];bv_omega
  have out := raw.symm
  refine ⟨u,⟨entry,site,peer,run,bound⟩,⟨⟨live,frame,same.trans h.keep,?_⟩,(searchEnd run).trans site.link,sp⟩,
    by rw [raw,writeView]⟩
  rw [raw,writeView]
  exact Slots.scratch e h.saved 80 (by decide) (by decide) (by decide) _

end Libp2p.ConnTeardown.X86_64
