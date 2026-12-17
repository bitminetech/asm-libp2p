import Proofs.ShellUdpSocketARM64WindowsDone
namespace Libp2p.ShellUdpSocket.ARM64.Windows
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable readWordWrite)
open SeenFind (subrange)
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
variable {b : Word} {s t u v : State} {m n : Memory} {fd : Word} {err : Code}

variable {post : Post} {cost : Nat}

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

end Libp2p.ShellUdpSocket.ARM64.Windows
