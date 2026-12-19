import Proofs.ConnTeardownX86_64Invoke1
import Proofs.HeapFreeX86_64Equal
import Models.ConnTeardownX86_64Free
import Proofs.ConnTeardownTrail
import Proofs.ConnTeardownX86_64Release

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

theorem invokeFree (e : Boundary rights c s) (env : FreeEnvironment rights c s before)
    (h : Held c s t) (site : ReleaseSite c t) (prev : before (project c.a (view t.mem)))
    (data : HeapFree.Inputs (view t.mem).read64 c.a.state (c.frame+64) c.a.q.rx) :
    ∃ u, FreeRun rights c t u ∧ At c s u (c.base+992) ∧
      freeState c c.a.q.rx before (project c.a (view u.mem)) := by
  obtain ⟨entry,inside⟩ := env.entry t h.frame h.live site prev e.geometry.rx data
  have term : HeapFree.X86_64.TerminationClaim := HeapFree.X86_64.equal.termination
  obtain ⟨u,run,abi,_,post,foot,_⟩ := HeapFree.X86_64.verified entry
  obtain ⟨_,_,bnd,_⟩ := term rights c.release t c.a.q.rx entry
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
  refine ⟨u,⟨entry,site,run,bnd⟩,⟨⟨status,frame,same.trans h.keep,h.saved.keep e unchanged⟩,pc.trans site.link,stack⟩,t,prev,site,data,?_⟩
  rw [post,view]

theorem clearConnection (e : Boundary rights c s) (env : FreeEnvironment rights c s before)
    (h : At c s t (c.base+957)) (prev : before (project c.a (view t.mem))) :
    ∃ u tr, ClearRun rights c t u tr ∧ At c s u (c.base+1040) ∧
      clear (writeState c.a) c.a.connection (freeState c c.a.q.rx before) (project c.a (view u.mem)) := by
  obtain ⟨a,ra,ha,ma,a0,a5⟩ := releaseAddress e h (env.fields _ prev).1
  obtain ⟨b,rb,hb,mb,b0,b1⟩ := releaseArgs e ha a0 a5
  obtain ⟨d,rd,hd,site,same,apart⟩ := toRelease e hb b0 b1
  have tr := Tracked.move (remember e (Tracked.start c.a c.frame (view a.mem)) 64 (c.a.q.rx.offset) (by decide) (by decide) (by decide)) mb
  have intact := carry (carry (show before (project c.a (view a.mem)) by rw [ma];exact prev) tr.1) same
  have pointer := (shield e apart 64 ⟨64,by decide,by decide,by decide,rfl⟩ (by decide)).trans (tr.read 64 _ rfl)
  obtain ⟨f,rf,hf,post⟩ := invokeFree e env hd site intact ⟨pointer,(env.fields _ intact).2⟩
  obtain ⟨g,rg,hg,mg,g4,g5⟩ := restoreAddress e hf
  obtain ⟨u,ru,hu,mu⟩ := clearParser e hg g4 g5
  refine ⟨u,(d,f),⟨(ra.append rb).append rd,rf,rg.append ru⟩,hu,?_⟩
  rw [mu,mg]
  exact ⟨_,⟨_,⟨_,⟨_,post,rfl⟩,rfl⟩,rfl⟩,rfl⟩

end Libp2p.ConnTeardown.X86_64
