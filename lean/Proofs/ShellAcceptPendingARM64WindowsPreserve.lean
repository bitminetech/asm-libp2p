import Proofs.ShellAcceptOneARM64WindowsEqual
namespace Libp2p.ShellAcceptOne.ARM64.Windows
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable readWordWrite)
open SeenFind (subrange)
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
variable {b : Word} {s t u v : State} {m n : Memory} {fd : Word} {err : Code} {snapshot : Memory}


namespace Pending

def Complete (snapshot : Memory) (_b : Word) (s t : State) (ans : Outcome) (n : Nat) :=
  Preserved s t ∧ Output s t ans ∧ Stable (owned s) s.mem t.mem ∧ PeerEq s snapshot t.mem ∧ n ≤ 80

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
  · rw [mem]
    exact h.saved.1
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

theorem configure (e : Boundary b s) (introPost : Valid snapshot post)
    (h : AtSetup snapshot b s u fd) (valid : fd ≠ invalid) (bound : cost ≤ 16) :
    Configure b s post u fd cost := by
  have entry := enterSetup e h
  have arg : ShellNonblock.ARM64.initial u = fd := by
    unfold ShellNonblock.ARM64.initial ShellNonblock.ARM64.field
    rw [h.arg]
    exact h.stored.2
  obtain ⟨y,seg,readyOp,sent⟩ := ShellNonblock.ARM64.send entry
  rw [arg] at readyOp
  refine ⟨entry,arg,y,seg,readyOp,fun _ g => ShellNonblock.ARM64.segment_unique g seg rfl,?_⟩
  intro v rc err mode last reply
  obtain ⟨t,tail,abi,out,foot,limit⟩ := ShellNonblock.ARM64.complete entry sent reply
  refine ⟨t,tail,abi,out,foot,limit,?_⟩
  have len := limit.1
  obtain ⟨t',seg',_,_,mem'⟩ := ShellNonblock.ARM64.receive entry sent reply
  have same := limit.2 t' seg'
  have stable : Stable (ShellNonblock.ARM64.privateBytes u) u.mem t.mem := by
    rw [← same,mem']
    exact ShellNonblock.ARM64.nativeFrame sent reply
  have stableWork : Stable (work s) u.mem t.mem :=
    widen stable h.area
  have keep := h.stored.work e stableWork
  have pc' : t.pc = SetupRet b := abi.2.1.trans h.resume
  have sp' : t.sp = frame s := by
    rw [abi.2.2.1,h.stack]
  have back : Resumed snapshot s t (SetupRet b) :=
    ⟨pc',abi.2.2.2,combine h.keep abi.1,sp',keep.1⟩
  have result := out.1
  by_cases ok : rc = 0
  · simp only [winsock,ShellNonblock.reference,if_pos ok] at result ⊢
    obtain ⟨z,g,endState,value⟩ := acceptSetup e back keep.2 result
    refine ⟨rfl,z,g,conclude e introPost endState (ans:=ready fd) value ⟨valid,rfl⟩ ?_⟩
    simp only [acceptTrace,List.length_cons,List.length_nil]
    omega
  · simp only [winsock,ShellNonblock.reference,if_neg ok] at result ⊢
    have ne : t.readReg64 .x0 ≠ 0 := by rw [result];decide
    obtain ⟨z,g,wait,value⟩ := denySetup e back keep.2 ne
    refine ⟨rfl,z,g,cleanup e introPost wait value valid err ?_⟩
    simp only [denyTrace,List.length_cons,List.length_nil]
    omega

theorem assemble (post : Memory → Post) (introPost : ∀ snapshot, Valid snapshot (post snapshot)) : Results post := by
  intro b s e
  obtain ⟨u,seg,requestOK,wait⟩ := launch e
  refine ⟨u,seg,requestOK,?_⟩
  intro v err reply
  have back := acceptReply e wait reply
  by_cases test : returned v = invalid
  · rw [if_pos test]
    obtain ⟨z,g,waitErr,invalidHandle⟩ := rejectHandle e back test
    refine ⟨by simp [opened,test],z,g,recover e (introPost v.mem) waitErr invalidHandle err ?_⟩
    exact (show 5 + 1 + 5 ≤ 65 by decide)
  · rw [if_neg test]
    obtain ⟨z,g,readyOp⟩ := admitHandle e back test
    refine ⟨by simp [opened,test],reply.accepted test,z,g,configure e (introPost v.mem) readyOp test ?_⟩
    exact (show 5 + 1 + 6 ≤ 16 by decide)

end Pending
end Libp2p.ShellAcceptOne.ARM64.Windows
