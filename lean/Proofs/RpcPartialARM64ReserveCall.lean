import Proofs.RpcPartialARM64Invoke0
import Models.RpcPartialARM64Reserve
import Proofs.ActionReserveARM64Equal

namespace Libp2p.RpcPartial.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

variable {c : Call} {s t u : State} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false

theorem actionDetermined {base : Word} {xs ys : List ShellEvent.ARM64.Observation}
    (one : ShellEvent.ARM64.ObservedRun base s xs t)
    (two : ShellEvent.ARM64.ObservedRun base s ys u)
    (eq : xs.length = ys.length) : t = u := by
  induction one generalizing u ys with
  | done => cases two <;> simp_all
  | next a _ ih =>
    cases two with
    | done => simp at eq
    | next b tail =>
      cases a with
      | retire _ _ f _ =>
        cases b with
        | retire _ _ g _ =>
          rw [← Option.some.inj (f.symm.trans g)] at tail
          exact ih tail (Nat.succ.inj eq)


theorem fillReads {m : Memory} {x v : Word} {n : Nat} (i k : Nat) (h : m.canRead x n = true) :
    (ShellEvent.fill poke v i m k).canRead x n = true := by
  induction k generalizing i m with
  | zero => exact h
  | succ k ih =>
    rw [ShellEvent.fill]
    exact ih _ (PeerEvict.ARM64.writeWordReadable _ _ _ h)

theorem takeSpace (e : Boundary c s) (env : ActionEnvironment c s)
    (h : Held c s t) (site : ReserveSite c t) (f : Fields)
    (valid : ShellEvent.Valid (action c.a.q f))
    (header : Header c.a t.mem.read64)
    (size : t.mem.read64 (c.frame+472) = word (action c.a.q f).length)
    (kind : t.mem.read64 (c.frame+480) = 20) :
    ∃ u, ActionRun c f t u ∧ At c s u (c.base+648) ∧
      u.readReg64 .x0 = ShellEvent.status (action c.a.q f) ∧
      Beyond c t.mem u.mem ∧
      u.mem = ShellEvent.appendRecord Arm64.Memory.write64 c.a.actions (action c.a.q f) t.mem := by
  have entry := env f t h.frame h.live site valid header size kind
  obtain ⟨_,_,bound,_⟩ := ActionReserve.ARM64.equal.termination c.reserve t (action c.a.q f) entry
  obtain ⟨v,rv,foot,perms,_⟩ := ActionReserve.ARM64.equal.memorySafety c.reserve t (action c.a.q f) entry
  let u := ShellEvent.ARM64.roll t (ShellEvent.ARM64.callSites (action c.a.q f))
  obtain ⟨loc,ip,status,out,traceEq⟩ := ShellEvent.ARM64.call_execution entry
  have run : ActionReserve.ARM64.Run c.reserve t u (action c.a.q f) := by
    have seen := loc.observed
    rw [traceEq] at seen
    exact seen
  obtain ⟨ambientEq,regs⟩ := ShellEvent.ARM64.abi_roll t (ShellEvent.ARM64.callSites (action c.a.q f))
  have vu := actionDetermined rv run rfl
  subst v
  have post : u.mem = ShellEvent.appendRecord poke c.a.actions (action c.a.q f) t.mem := by
    unfold ShellEvent.ARM64.expected at out
    rw [site.state] at out
    exact out
  rw [site.state] at foot
  have outside (x : Word) (no : ¬(c.nested x ∨ c.a.writes x)) :
      u.mem.cells x = t.mem.cells x := by
    apply foot
    rintro ⟨j,eq⟩
    exact no (.inr (.inr ⟨j.val,j.isLt,eq⟩))
  have unchanged : Beyond c t.mem u.mem := by
    intro x no
    simp only [Memory.read8,outside x no]
  have sub (x : Word) (no : ¬ c.owned x) : ¬(c.nested x ∨ c.a.writes x) :=
    fun hx => no (hx.imp_left nestedStack)
  have frame : Same c s u.mem := by
    refine ⟨fun x no => (outside x (sub x no)).trans (h.frame.cells x no),?_,?_⟩
    · intro x n ok
      rw [post]
      unfold ShellEvent.appendRecord
      split
      · apply fillReads
        repeat apply PeerEvict.ARM64.writeWordReadable
        exact h.frame.read _ _ ok
      · exact h.frame.read _ _ ok
    · intro x n ok
      rw [Memory.canWrite,allPerm_congr perms]
      exact h.frame.write _ _ ok

  have live : u.status = t.status := by have eq := congrArg State.status ambientEq; exact eq
  have sp : u.sp = t.sp := by have eq := congrArg State.sp ambientEq; exact eq
  have keep : kept s u := by
    refine ⟨?_,?_,?_⟩
    · apply Eq.trans _ h.keep.1
      unfold retained ScoreMeshLeave.ARM64.retained
      rw [show ambient u = ambient t from ambientEq]
    · intro j lo hi
      refine (regs j ?_).trans (h.keep.2.1 j lo hi)
      exact (by decide : ∀ j : BitVec 5, 18 ≤ j.toNat → j ∉ ([0,1,2,3,4,5,6] : List (BitVec 5))) j lo
    · intro j lo hi
      have eq := congrArg (fun a : State => a.readVReg128 j) ambientEq
      exact eq.trans (h.keep.2.2 j lo hi)
  refine ⟨u,⟨entry,site,run,bound⟩,⟨⟨live.trans h.live,frame,keep,h.saved.keep e unchanged⟩,ip.trans site.link,sp.trans site.stack⟩,status,unchanged,?_⟩
  rw [post]
  rfl

end Libp2p.RpcPartial.ARM64
