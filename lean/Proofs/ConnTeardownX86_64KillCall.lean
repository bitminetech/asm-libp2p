import Proofs.ConnTeardownX86_64Invoke0
import Proofs.StreamKillX86_64Equal
import Models.ConnTeardownX86_64Drain

namespace Libp2p.ConnTeardown.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)

variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false


variable {r : StreamKill.Request}

theorem executeKill (e : Boundary rights c s) (env : StreamEnvironment rights c s)
    {done tail : List StreamKill.Request} (atHead : c.a.q.streams = done ++ r :: tail)
    (hr : Member c.a.q r) (h : Held c s t) (site : KillSite c t)
    (before : prior c s done (project c.a (view t.mem)))
    (data : StreamKill.Inputs (view t.mem).read64 c.a.state (c.frame+64) c.a.actions r) :
    ∃ u, KillRun rights c r t u ∧ At c s u (c.base+467) ∧
      killState c r (prior c s done) (project c.a (view u.mem)) := by
  obtain ⟨entry,inside⟩ := env.entry done r tail atHead t h.frame h.live site before hr.valid data
  obtain ⟨u,run,abi,_,post,foot⟩ := StreamKill.X86_64.verified entry
  have term : StreamKill.X86_64.TerminationClaim := StreamKill.X86_64.equal.termination
  obtain ⟨v,_,unique,bnd⟩ := term rights c.kill t r entry
  have eq := unique _ run
  subst v
  have outside (x : Word) (no : ¬(c.nested x ∨ c.a.writes x)) :
      u.mem.read x = t.mem.read x :=
    foot x (fun hy => no (inside x hy))
  have unchanged : Beyond c (view t.mem) (view u.mem) := by
    intro x no
    exact outside x no
  have sub (x : Word) (no : ¬ c.owned x) : ¬(c.nested x ∨ c.a.writes x) :=
    fun hx => no (hx.imp_left nestedStack)
  have frame : Same c s u.mem := by
    exact fun x no => (outside x (sub x no)).trans (h.frame x no)
  have same : kept u = kept t := by
    obtain ⟨b,bp,g,h',i,j,fs,gs,xm,csr0,mm⟩ := abi.1
    simp only [kept,ScoreMeshLeave.X86_64.saved,b,bp,g,h',i,j,fs,gs,xm,csr0,mm]
  have stack : u.regs.rsp = c.frame := by
    rw [abi.2.2.1,site.stack];bv_omega
  have status := abi.2.2.2
  have pc := abi.2.1
  refine ⟨u,⟨entry,site,run,bnd⟩,⟨⟨status,frame,same.trans h.keep,h.saved.keep e unchanged⟩,pc.trans site.link,stack⟩,t,before,site,data,?_⟩
  rw [post,view]

end Libp2p.ConnTeardown.X86_64
