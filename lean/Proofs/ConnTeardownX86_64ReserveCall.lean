import Proofs.ConnTeardownX86_64Invoke1
import Proofs.ActionReserveX86_64Equal
import Models.ConnTeardownX86_64Reserve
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

theorem actionEnd {rights : ShellEvent.X86_64.Rights} {base stop : Val} {s t : Cpu} {events : List Observation}
    (run : ShellEvent.X86_64.FirstReturn rights base stop s events t) : t.rip = stop := by
  induction run with
  | done _ ret => exact ret
  | next _ _ _ _ _ _ _ ih => exact ih

theorem takeSpace (e : Boundary rights c s) (env : ActionEnvironment rights c s before)
    (h : Held c s t) (site : ReserveSite c t)
    (prev : marked c before (project c.a (view t.mem)))
    (size : (view t.mem).read64 (c.frame+64) = 32)
    (kind : (view t.mem).read64 (c.frame+72) = 9) :
    ∃ u, ActionRun rights c t u ∧ At c s u (c.base+898) ∧
      u.regs.rax = ShellEvent.status (reservation c.a.q) ∧
      reservedState c.a (reservation c.a.q) (marked c before) (project c.a (view u.mem)) := by
  have entry := env.entry t h.frame h.live site prev e.geometry.action (env.header _ prev) size kind
  obtain ⟨_,_,bound,uniq,_⟩ := ActionReserve.X86_64.equal.termination (actionRights rights) c.reserve t (reservation c.a.q) entry
  obtain ⟨v,rv,foot,_⟩ := ActionReserve.X86_64.equal.memorySafety (actionRights rights) c.reserve t (reservation c.a.q) entry
  obtain ⟨u,run,_,status,live,stack,keep,out⟩ := ShellEvent.X86_64.call entry
  have vu := (uniq _ _ rv).1.trans (uniq _ _ run).1.symm
  subst v
  have post : u.mem = ShellEvent.appendRecord poke c.a.actions (reservation c.a.q) t.mem := by
    unfold ShellEvent.X86_64.expected at out
    rw [site.state] at out
    exact out
  rw [site.state] at foot
  have outside (x : Word) (no : ¬(c.nested x ∨ c.a.writes x)) :
      u.mem.read x = t.mem.read x := by
    apply foot
    rintro ⟨j,eq⟩
    exact no (.inr (.inr ⟨j,eq⟩))
  have unchanged : Beyond c (view t.mem) (view u.mem) := by
    intro x no
    exact outside x no
  have sub (x : Word) (no : ¬ c.owned x) : ¬(c.nested x ∨ c.a.writes x) :=
    fun hx => no (hx.imp_left nestedStack)
  have frame : Same c s u.mem := by
    exact fun x no => (outside x (sub x no)).trans (h.frame x no)
  obtain ⟨bx,bp,r12,r13,r14,r15,_,fs,gs,xmm,mx,mm⟩ := keep
  have saved : kept u = kept t := by
    simp only [kept,ScoreMeshLeave.X86_64.saved,bx,bp,r12,r13,r14,r15,fs,gs,xmm,mx,mm]
  have sp : u.regs.rsp = c.frame := by rw [stack,site.stack]; bv_omega
  refine ⟨u,⟨entry,site,run,bound⟩,⟨⟨live,frame,saved.trans h.keep,h.saved.keep e unchanged⟩,(actionEnd run).trans site.link,sp⟩,status,?_⟩
  rw [post]
  unfold reservedState ActionReserve.appendRecord ShellEvent.appendRecord
  split
  · simp only [reservation,ShellEvent.fill,writeView]
    exact ⟨_,⟨_,⟨_,⟨_,⟨_,prev,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩
  · exact prev

end Libp2p.ConnTeardown.X86_64
