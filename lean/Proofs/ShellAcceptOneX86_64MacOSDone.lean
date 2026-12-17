import Proofs.ShellAcceptOneX86_64MacOSExit
namespace Libp2p.ShellAcceptOne.X86_64.MacOS
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)
open PeerEvict.X86_64 (Stable readStored)
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
variable {r : Rights} {τ : Word} {b : Word} {s t u v : Cpu} {m n : Mem} {fd : Word} {err : Code} {snapshot : Mem}


def Complete (snapshot : Mem) (τ : Word) (_b : Word) (s t : Cpu) (ans : Outcome) (n : Nat) :=
  Preserved s t ∧ Output s t ans ∧ Footprint τ s t ∧ PeerEq s snapshot t.mem ∧ n ≤ 100

def Valid (snapshot : Mem) (post : Post) := ∀ τ b s t ans n, Complete snapshot τ b s t ans n → post τ b s t ans n

variable {post : Post} {cost : Nat}

theorem conclude (e : Boundary r τ b s) (introPost : Valid snapshot post)
    (h : Resumed snapshot τ s v (exitPC b)) {ans : Outcome}
    (value : v.mem.readSize .q (context s) = ans.result)
    (owner : match ans.owner with
      | .none => ∃ err, ans = failed err
      | .caller fd => fd ≠ invalid ∧ ans = ready fd)
    (bound : cost ≤ 97) : Conclude r τ b s post v ans cost := by
  obtain ⟨t,g,abi,status,mem⟩ := close e h
  refine ⟨t,g,introPost τ b s t ans _ ⟨abi,⟨status,?_,owner⟩,?_,?_,?_⟩⟩
  · rw [mem,value]
  · unfold Footprint
    rw [mem]
    exact h.saved.1
  · rw [mem]
    exact h.saved.2.2
  · change cost + 3 ≤ 100
    omega

theorem recover (e : Boundary r τ b s) (introPost : Valid snapshot post)
    (h : Waiting snapshot τ s u (errorPC b) (errorRet b))
    (value : u.mem.readSize .q (context s) = invalid) (err : Code) (bound : cost ≤ 85) :
    Recover r τ b s post u none err cost := by
  refine ⟨h.native e e.errorCode,?_⟩
  intro v reply
  have st : Stored snapshot τ s v.mem invalid := Stored.work e ⟨h.saved,value⟩ (h.changes reply.1)
  obtain ⟨y,g,endState,error⟩ := abandonHandle e (h.resumeAt e reply.1) st.2 reply
  refine ⟨rfl,y,g,conclude e introPost endState (ans:=failed err) error ⟨err,rfl⟩ ?_⟩
  change cost + 1 + 7 ≤ 97
  omega

theorem cleanup (e : Boundary r τ b s) (introPost : Valid snapshot post)
    (h : Waiting snapshot τ s u (errorPC b) (errorRet b))
    (value : u.mem.readSize .q (context s) = fd) (valid : fd ≠ invalid) (err : Code) (bound : cost ≤ 85) :
    Recover r τ b s post u (some fd) err cost := by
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

end Libp2p.ShellAcceptOne.X86_64.MacOS
