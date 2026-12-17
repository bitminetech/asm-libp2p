import Proofs.ShellAcceptOneARM64WindowsExit
namespace Libp2p.ShellAcceptOne.ARM64.Windows
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable readWordWrite)
open SeenFind (subrange)
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
variable {b : Word} {s t u v : State} {m n : Memory} {fd : Word} {err : Code} {snapshot : Memory}


def Complete (snapshot : Memory) (_b : Word) (s t : State) (ans : Outcome) (n : Nat) :=
  Preserved s t ∧ Output s t ans ∧ Footprint s t ∧ PeerEq s snapshot t.mem ∧ n ≤ 80

def Valid (snapshot : Memory) (post : Post) := ∀ b s t ans n, Complete snapshot b s t ans n → post b s t ans n

variable {post : Post} {cost : Nat}

theorem conclude (e : Boundary b s) (introPost : Valid snapshot post)
    (h : Resumed snapshot s v (exitPC b)) {ans : Outcome}
    (value : v.mem.read64 (context s) = ans.result)
    (owner : match ans.owner with
      | .none => ∃ err, ans = failed err
      | .caller fd => fd ≠ invalid ∧ ans = ready fd)
    (bound : cost ≤ 77) : Conclude b s post v ans cost := by
  obtain ⟨t,g,abi,status,mem⟩ := close e h
  refine ⟨t,g,introPost b s t ans _ ⟨abi,⟨status,?_,owner⟩,?_,?_,?_⟩⟩
  · rw [mem,value]
  · unfold Footprint
    rw [mem]
    exact h.saved.1.2.2.2
  · rw [mem]
    exact h.saved.2.2.2.2
  · change cost + 3 ≤ 80
    omega

theorem recover (e : Boundary b s) (introPost : Valid snapshot post)
    (h : Waiting snapshot s u (errorPC b) (errorRet b))
    (value : u.mem.read64 (context s) = invalid) (err : Code) (bound : cost ≤ 65) :
    Recover b s post u none err cost := by
  refine ⟨h.native e e.errorCode,?_⟩
  intro v reply
  have st : Stored snapshot s v.mem invalid := Stored.work e ⟨h.saved,value⟩ (h.changes reply.1)
  obtain ⟨y,g,endState,error⟩ := abandonHandle e (h.resumeAt e reply.1) st.2 reply
  refine ⟨rfl,y,g,conclude e introPost endState (ans:=failed err) error ⟨err,rfl⟩ ?_⟩
  change cost + 1 + 7 ≤ 77
  omega

theorem cleanup (e : Boundary b s) (introPost : Valid snapshot post)
    (h : Waiting snapshot s u (errorPC b) (errorRet b))
    (value : u.mem.read64 (context s) = fd) (valid : fd ≠ invalid) (err : Code) (bound : cost ≤ 65) :
    Recover b s post u (some fd) err cost := by
  refine ⟨h.native e e.errorCode,?_⟩
  intro v reply
  have st : Stored snapshot s v.mem fd := Stored.work e ⟨h.saved,value⟩ (h.changes reply.1)
  obtain ⟨y,g,wait,arg,error⟩ := releaseHandle e (h.resumeAt e reply.1) st.2 valid reply
  refine ⟨rfl,y,g,⟨wait.native e e.closeCode,arg,valid⟩,?_⟩
  intro t finished
  have keep := (held e (wait.changes finished)).trans error
  refine ⟨rfl,conclude e introPost (wait.resumeAt e finished) (ans:=failed err) keep ⟨err,rfl⟩ ?_⟩
  change cost + 1 + 8 + 1 ≤ 77
  omega

end Libp2p.ShellAcceptOne.ARM64.Windows
