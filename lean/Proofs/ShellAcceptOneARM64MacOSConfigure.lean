import Proofs.ShellAcceptOneARM64MacOSDone
import Proofs.ShellAcceptOneARM64MacOSChild
namespace Libp2p.ShellAcceptOne.ARM64.MacOS
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable readWordWrite)
open SeenFind (subrange)
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
variable {τ : Word} {b : Word} {s t u v : State} {m n : Memory} {fd : Word} {err : Code} {snapshot : Memory}

variable {post : Post} {cost : Nat}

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

end Libp2p.ShellAcceptOne.ARM64.MacOS
