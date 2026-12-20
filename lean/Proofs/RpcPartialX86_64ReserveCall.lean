import Proofs.RpcPartialX86_64Invoke0
import Models.RpcPartialX86_64Reserve
import Proofs.ActionReserveX86_64Equal

namespace Libp2p.RpcPartial.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)

variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false

theorem actionEnd {rights : ShellEvent.X86_64.Rights} {base stop : Val} {s t : Cpu} {events : List Observation}
    (run : ShellEvent.X86_64.FirstReturn rights base stop s events t) : t.rip = stop := by
  induction run with
  | done _ ret => exact ret
  | next _ _ _ _ _ _ _ ih => exact ih


theorem fillView  (t : Mem) (v : Word) (i k : Nat) :
    view (ShellEvent.fill poke v i t k) =
      ShellEvent.fill Arm64.Memory.write64 v i (view t) k := by
  induction k generalizing i t with
  | zero => rfl
  | succ k ih =>
    rw [ShellEvent.fill,ShellEvent.fill,ih,writeView]

theorem takeSpace (e : Boundary rights c s) (env : ActionEnvironment rights c s)
    (h : Held c s t) (site : ReserveSite c t) (f : Fields)
    (valid : ShellEvent.Valid (action c.a.q f))
    (header : Header c.a (view t.mem).read64)
    (size : (view t.mem).read64 (c.frame+472) = word (action c.a.q f).length)
    (kind : (view t.mem).read64 (c.frame+480) = 20) :
    ∃ u, ActionRun rights c f t u ∧ At c s u (c.base+820) ∧
      u.regs.rax = ShellEvent.status (action c.a.q f) ∧
      Beyond c (view t.mem) (view u.mem) ∧
      (view u.mem) = ShellEvent.appendRecord Arm64.Memory.write64 c.a.actions (action c.a.q f) (view t.mem) := by
  have entry := env f t h.frame h.live site valid header size kind
  obtain ⟨_,_,bound,uniq,_⟩ := ActionReserve.X86_64.equal.termination (actionRights rights) c.reserve t (action c.a.q f) entry
  obtain ⟨v,rv,foot,_⟩ := ActionReserve.X86_64.equal.memorySafety (actionRights rights) c.reserve t (action c.a.q f) entry
  obtain ⟨u,run,_,status,live,stack,keep,out⟩ := ShellEvent.X86_64.call entry
  have vu := (uniq _ _ rv).1.trans (uniq _ _ run).1.symm
  subst v
  have post : u.mem = ShellEvent.appendRecord poke c.a.actions (action c.a.q f) t.mem := by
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
  refine ⟨u,⟨entry,site,run,bound⟩,⟨⟨live,frame,saved.trans h.keep,h.saved.keep e unchanged⟩,(actionEnd run).trans site.link,sp⟩,status,unchanged,?_⟩
  rw [post]
  unfold ShellEvent.appendRecord
  split
  · simp only [fillView,writeView]
  · rfl

end Libp2p.RpcPartial.X86_64
