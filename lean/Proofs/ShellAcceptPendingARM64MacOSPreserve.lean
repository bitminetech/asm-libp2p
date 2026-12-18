import Proofs.ShellAcceptOneARM64MacOSEqual
namespace Libp2p.ShellAcceptOne.ARM64.MacOS
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable readWordWrite)
open SeenFind (subrange)
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
variable {τ : Word} {b : Word} {s t u v : State} {m n : Memory} {fd : Word} {err : Code} {snapshot : Memory}


namespace Pending

def Complete (snapshot : Memory) (τ : Word) (_b : Word) (s t : State) (ans : Outcome) (n : Nat) :=
  Preserved s t ∧ Output s t ans ∧ Stable (owned τ s) s.mem t.mem ∧ PeerEq s snapshot t.mem ∧ n ≤ 100

def Valid (snapshot : Memory) (post : Post) := ∀ τ b s t ans n, Complete snapshot τ b s t ans n → post τ b s t ans n

variable {post : Post} {cost : Nat}

theorem conclude (e : Boundary τ b s) (introPost : Valid snapshot post)
    (h : Resumed snapshot τ s v (exitPC b)) {ans : Outcome}
    (value : v.mem.read64 (context s) = ans.result)
    (owner : match ans.owner with
      | .none => ∃ err, ans = failed err
      | .caller fd => fd ≠ invalid ∧ ans = ready fd)
    (bound : cost ≤ 97) : Conclude τ b s post v ans cost := by
  obtain ⟨t,g,abi,status,mem⟩ := close e h
  refine ⟨t,g,introPost τ b s t ans _ ⟨abi,⟨status,?_,owner⟩,?_,?_,?_⟩⟩
  · rw [mem,value]
  · rw [mem]
    exact h.saved.1
  · rw [mem]
    exact h.saved.2.2.2.2
  · change cost + 3 ≤ 100
    omega

theorem recover (e : Boundary τ b s) (introPost : Valid snapshot post)
    (h : Waiting snapshot τ s u (errorPC b) (errorRet b))
    (value : u.mem.read64 (context s) = invalid) (err : Code) (bound : cost ≤ 85) :
    Recover τ b s post u none err cost := by
  refine ⟨h.native e e.errorCode,?_⟩
  intro v reply
  have st : Stored snapshot τ s v.mem invalid := Stored.work e ⟨h.saved,value⟩ (h.changes reply.1)
  obtain ⟨y,g,endState,error⟩ := abandonHandle e (h.resumeAt e reply.1) st.2 reply
  refine ⟨rfl,y,g,conclude e introPost endState (ans:=failed err) error ⟨err,rfl⟩ ?_⟩
  change cost + 1 + 7 ≤ 97
  omega

theorem cleanup (e : Boundary τ b s) (introPost : Valid snapshot post)
    (h : Waiting snapshot τ s u (errorPC b) (errorRet b))
    (value : u.mem.read64 (context s) = fd) (valid : fd ≠ invalid) (err : Code) (bound : cost ≤ 85) :
    Recover τ b s post u (some fd) err cost := by
  refine ⟨h.native e e.errorCode,?_⟩
  intro v reply
  have st : Stored snapshot τ s v.mem fd := Stored.work e ⟨h.saved,value⟩ (h.changes reply.1)
  obtain ⟨y,g,wait,arg,error⟩ := releaseHandle e (h.resumeAt e reply.1) st.2 valid reply
  refine ⟨rfl,y,g,⟨wait.native e e.closeCode,arg,valid⟩,?_⟩
  intro t finished
  have keep := (held e (wait.changes finished)).trans error
  refine ⟨rfl,conclude e introPost (wait.resumeAt e finished) (ans:=failed err) keep ⟨err,rfl⟩ ?_⟩
  change cost + 1 + 8 + 1 ≤ 97
  omega

theorem configure (e : Boundary τ b s) (introPost : Valid snapshot post)
    (h : AtSetup snapshot τ b s u fd) (valid : fd ≠ invalid) (bound : cost ≤ 16) :
    Configure τ b s post u fd cost := by
  have entry := enterSetup e h
  have arg : ShellPrepare.ARM64.fd u = fd := by
    unfold ShellPrepare.ARM64.fd ShellPrepare.ARM64.requestPtr
    rw [h.arg]
    exact h.stored.2
  refine ⟨entry,arg,?_⟩
  intro prior
  unfold darwin
  have ref : ShellPrepare.reference fd prior = ShellPrepare.reference (ShellPrepare.ARM64.fd u) prior := by rw [arg]
  rw [ref]
  apply ShellPrepare.ARM64.AcceptedConstructor.assemble
  case a => exact entry
  intro base' x t ans count complete same source
  subst base' x
  obtain ⟨abi,out,foot,consistent,len⟩ := complete
  refine ⟨abi,out,foot.2.2.2,?_⟩
  have stableWork : Stable (work τ s) u.mem t.mem :=
    widen foot h.area
  have keep := h.stored.work e stableWork
  have pc' : t.pc = SetupRet b := abi.2.1.trans h.resume
  have sp' : t.sp = frame s := by
    rw [abi.2.2.1,h.stack]
  have back : Resumed snapshot τ s t (SetupRet b) :=
    ⟨pc',abi.2.2.2,combine h.keep abi.1,sp',keep.1⟩
  have result : t.mem.read64 (context s+40) = ans.value := by
    have eq := out.2
    unfold ShellPrepare.ARM64.output at eq
    rw [h.out] at eq
    exact eq
  cases ok : ans.error with
  | none =>
    have zero := consistent.mpr ok
    rw [zero] at result
    obtain ⟨z,g,endState,value⟩ := acceptSetup e back keep.2 result
    refine ⟨rfl,z,g,conclude e introPost endState (ans:=ready fd) value ⟨valid,rfl⟩ ?_⟩
    simp only [acceptTrace,List.length_cons,List.length_nil]
    omega
  | some err =>
    have ne : t.mem.read64 (context s+40) ≠ 0 := by
      intro bad
      rw [result] at bad
      have no := consistent.mp bad
      rw [ok] at no
      cases no
    obtain ⟨z,g,wait,value⟩ := denySetup e back keep.2 ne
    refine ⟨rfl,z,g,cleanup e introPost wait value valid err ?_⟩
    simp only [denyTrace,List.length_cons,List.length_nil]
    omega

theorem assemble (post : Memory → Post) (introPost : ∀ snapshot, Valid snapshot (post snapshot)) : Results post := by
  intro τ b s e
  obtain ⟨u,seg,requestOK,wait⟩ := launch e
  refine ⟨u,seg,requestOK,?_⟩
  intro v err reply
  have back := acceptReply e wait reply
  by_cases test : returned v = invalid
  · rw [if_pos test]
    obtain ⟨z,g,waitErr,invalidHandle⟩ := rejectHandle e back test
    refine ⟨by simp [opened,test],z,g,recover e (introPost v.mem) waitErr invalidHandle err ?_⟩
    exact (show 5 + 1 + 6 ≤ 85 by decide)
  · rw [if_neg test]
    obtain ⟨z,g,readyOp⟩ := admitHandle e back test
    refine ⟨by simp [opened,test],reply.accepted test,z,g,configure e (introPost v.mem) readyOp test ?_⟩
    exact (show 5 + 1 + 8 ≤ 16 by decide)

end Pending
end Libp2p.ShellAcceptOne.ARM64.MacOS
