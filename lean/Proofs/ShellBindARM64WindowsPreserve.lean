import Proofs.ShellUdpSocketARM64WindowsEqual
namespace Libp2p.ShellUdpSocket.ARM64.Windows
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable readWordWrite)
open SeenFind (subrange)
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
variable {b : Word} {s t u v : State} {m n : Memory} {fd : Word} {err : Code}


namespace Bind

def Complete (_b : Word) (s t : State) (ans : Outcome) (n : Nat) :=
  Preserved s t ∧ Output s t ans ∧ Stable (owned s) s.mem t.mem ∧ n ≤ 80

def Valid (post : Post) := ∀ b s t ans n, Complete b s t ans n → post b s t ans n

variable {post : Post} {cost : Nat}

theorem conclude (e : Boundary b s) (introPost : Valid post)
    (h : Resumed s v (exitPC b)) {ans : Outcome}
    (value : v.mem.read64 (context s) = ans.result)
    (owner : match ans.owner with
      | .none => ∃ err, ans = failed err
      | .caller fd => fd ≠ invalid ∧ ans = ready fd)
    (bound : cost ≤ 77) : Conclude b s post v ans cost := by
  obtain ⟨t,g,abi,status,mem⟩ := close e h
  refine ⟨t,g,introPost b s t ans _ ⟨abi,⟨status,?_,owner⟩,?_,?_⟩⟩
  · rw [mem,value]
  · rw [mem]
    exact h.saved.1
  · change cost + 3 ≤ 80
    omega

theorem recover (e : Boundary b s) (introPost : Valid post)
    (h : Waiting s u (errorPC b) (errorRet b))
    (value : u.mem.read64 (context s) = invalid) (err : Code) (bound : cost ≤ 65) :
    Recover b s post u none err cost := by
  refine ⟨h.native e e.errorCode,?_⟩
  intro v reply
  have st : Stored s v.mem invalid := Stored.work e ⟨h.saved,value⟩ (h.changes reply.1)
  obtain ⟨y,g,endState,error⟩ := abandonHandle e (h.resumeAt e reply.1) st.2 reply
  refine ⟨rfl,y,g,conclude e introPost endState (ans:=failed err) error ⟨err,rfl⟩ ?_⟩
  change cost + 1 + 7 ≤ 77
  omega

theorem cleanup (e : Boundary b s) (introPost : Valid post)
    (h : Waiting s u (errorPC b) (errorRet b))
    (value : u.mem.read64 (context s) = fd) (valid : fd ≠ invalid) (err : Code) (bound : cost ≤ 65) :
    Recover b s post u (some fd) err cost := by
  refine ⟨h.native e e.errorCode,?_⟩
  intro v reply
  have st : Stored s v.mem fd := Stored.work e ⟨h.saved,value⟩ (h.changes reply.1)
  obtain ⟨y,g,wait,arg,error⟩ := releaseHandle e (h.resumeAt e reply.1) st.2 valid reply
  refine ⟨rfl,y,g,⟨wait.native e e.closeCode,arg,valid⟩,?_⟩
  intro t finished
  have keep := (held e (wait.changes finished)).trans error
  refine ⟨rfl,conclude e introPost (wait.resumeAt e finished) (ans:=failed err) keep ⟨err,rfl⟩ ?_⟩
  change cost + 1 + 8 + 1 ≤ 77
  omega

theorem suppress (e : Boundary b s) (introPost : Valid post)
    (h : AtReset b s u fd) (valid : fd ≠ invalid) (bound : cost ≤ 36) :
    Suppress b s post u fd cost := by
  have entry := enterReset e h
  have arg : ShellNoConnreset.ARM64.initial u = fd := by
    unfold ShellNoConnreset.ARM64.initial ShellNoConnreset.ARM64.field
    rw [h.arg]
    exact h.stored.2
  obtain ⟨y,seg,readyOp,sent⟩ := ShellNoConnreset.ARM64.send entry
  rw [arg] at readyOp
  refine ⟨entry,arg,y,seg,readyOp,fun _ g => ShellNoConnreset.ARM64.segment_unique g seg rfl,?_⟩
  intro v rc err mode last reply
  obtain ⟨t,tail,abi,out,foot,limit⟩ := ShellNoConnreset.ARM64.complete entry sent reply
  refine ⟨t,tail,abi,out,foot,limit,?_⟩
  have len := limit.1
  obtain ⟨t',seg',_,_,mem'⟩ := ShellNoConnreset.ARM64.receive entry sent reply
  have same := limit.2 t' seg'
  have stable : Stable (ShellNoConnreset.ARM64.privateBytes u) u.mem t.mem := by
    rw [← same,mem']
    exact ShellNoConnreset.ARM64.nativeFrame sent reply
  have stableWork : Stable (work s) u.mem t.mem :=
    widen stable h.area
  have keep := h.stored.work e stableWork
  have pc' : t.pc = ResetRet b := abi.2.1.trans h.resume
  have sp' : t.sp = frame s := by
    rw [abi.2.2.1,h.stack]
  have back : Resumed s t (ResetRet b) :=
    ⟨pc',abi.2.2.2,combine h.keep abi.1,sp',keep.1⟩
  obtain ⟨z,g,endState,value⟩ := ignoreSetup e back keep.2
  refine ⟨z,g,conclude e introPost endState (ans:=ready fd) value ⟨valid,rfl⟩ ?_⟩
  simp only [ignoreTrace,List.length_cons,List.length_nil]
  omega

theorem configure (e : Boundary b s) (introPost : Valid post)
    (h : AtSetup b s u fd) (valid : fd ≠ invalid) (bound : cost ≤ 16) :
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
  have back : Resumed s t (SetupRet b) :=
    ⟨pc',abi.2.2.2,combine h.keep abi.1,sp',keep.1⟩
  have result := out.1
  by_cases ok : rc = 0
  · simp only [winsock,ShellNonblock.reference,if_pos ok] at result ⊢
    obtain ⟨z,g,endState⟩ := acceptSetup e back keep.2 result
    refine ⟨rfl,z,g,suppress e introPost endState valid ?_⟩
    simp only [acceptTrace,List.length_cons,List.length_nil]
    omega
  · simp only [winsock,ShellNonblock.reference,if_neg ok] at result ⊢
    have ne : t.readReg64 .x0 ≠ 0 := by rw [result];decide
    obtain ⟨z,g,wait,value⟩ := denySetup e back keep.2 ne
    refine ⟨rfl,z,g,cleanup e introPost wait value valid err ?_⟩
    simp only [denyTrace,List.length_cons,List.length_nil]
    omega

theorem assemble (post : Post) (introPost : Valid post) : Results post := by
  intro b s e
  obtain ⟨u,seg,requestOK,wait⟩ := launch e
  refine ⟨u,seg,requestOK,?_⟩
  intro v err reply
  have back := wait.resumeAt e reply
  by_cases test : returned v = invalid
  · rw [if_pos test]
    obtain ⟨z,g,waitErr,invalidHandle⟩ := rejectHandle e back test
    refine ⟨by simp [opened,test],z,g,recover e introPost waitErr invalidHandle err ?_⟩
    exact (show 7 + 1 + 5 ≤ 65 by decide)
  · rw [if_neg test]
    obtain ⟨z,g,readyOp⟩ := admitHandle e back test
    refine ⟨by simp [opened,test],z,g,configure e introPost readyOp test ?_⟩
    exact (show 7 + 1 + 6 ≤ 16 by decide)

end Bind
end Libp2p.ShellUdpSocket.ARM64.Windows
