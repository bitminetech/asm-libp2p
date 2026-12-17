import Proofs.ShellAcceptOneARM64MacOSMemory
namespace Libp2p.ShellAcceptOne.ARM64.MacOS
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable readWordWrite)
open SeenFind (subrange)
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
variable {τ : Word} {b : Word} {s t u v : State} {m n : Memory} {fd : Word} {err : Code} {snapshot : Memory}

structure AtSetup (snapshot : Memory) (τ : Word) (b : Word) (s : State) (u : State) (fd : Word) : Prop where
  pc : u.pc = SetupPC b
  live : u.status = .Running
  keep : Retained s u
  stack : u.sp = frame s
  stored : Stored snapshot τ s u.mem fd
  arg : u.readReg64 .x0 = context s
  resume : u.readReg64 .lr = SetupRet b
  out : u.readReg64 .x1 = context s+40

theorem AtSetup.area (h : AtSetup snapshot τ b s u fd) (p : Word) (h₁ : ShellPrepare.ARM64.owned u p) : work τ s p := by
  have z : Setup.owned s p := by
    simp only [ShellPrepare.ARM64.frame,ShellPrepare.ARM64.requestPtr,ShellPrepare.ARM64.output,ShellPrepare.ARM64.body,ShellPrepare.ARM64.scratch,ShellPrepare.ARM64.privateBytes,ShellPrepare.ARM64.owned,ShellPrepare.ARM64.inputs,h.stack,h.arg,h.out,h.resume] at h₁
    exact h₁
  exact .inl z

theorem enterSetup (e : Boundary τ b s) (h : AtSetup snapshot τ b s u fd) :
    ShellPrepare.ARM64.Boundary (SetupPC b) u := by
  have st := h.stored.1.1
  have g := e.setup
  have exec (p : Word) (k : Nat) (hx : s.mem.canExec p k = true) : u.mem.canExec p k = true := by
    unfold Memory.canExec at *
    induction k generalizing p with
    | zero => exact hx
    | succ k ih =>
      simp only [Memory.allPerm,Bool.and_eq_true,st.1] at hx ⊢
      exact ⟨hx.1,ih _ hx.2⟩
  have cmd : u.mem.read64 (context s+8) = 4 ∧ u.mem.read64 (context s+16) = 4 ∧
      u.mem.read64 (context s+24) = 2 ∧ u.mem.read64 (context s+32) = 1 := by
    rw [source e st (p:=context s+8) (by simp [options]),source e st (p:=context s+16) (by simp [options]),
        source e st (p:=context s+24) (by simp [options]),source e st (p:=context s+32) (by simp [options])]
    exact e.commands
  refine {
    code := ShellPrepare.ARM64.image_transport g.code fun j => st.2.2.2 _ fun hit => (e.setupFree _ hit).1 ⟨j,rfl⟩
    start := h.pc
    running := h.live
    codeExtent := g.codeExtent
    stackAlignment := ?_
    stackExtent := ?_
    returnExecutable := ?_
    returnAlignment := ?_
    returnOutside := ?_
    apiCode := exec _ _ g.apiCode
    apiAligned := g.apiAligned
    apiExtent := g.apiExtent
    placement := g.placement
    childCode := ShellFcntl.ARM64.image_transport g.childCode fun j => st.2.2.2 _ fun hit => (e.childFree _ hit).1 ⟨j,rfl⟩
    childApi := exec _ _ g.childApi
    childAligned := g.childAligned
    continuation := fun j => ⟨exec _ _ (g.continuation j).1,(g.continuation j).2⟩
    outside := g.outside
    layout := ?_
    extent := ?_
    commands := ?_
    sources := ?_
    outFree := ?_
    stackFree := ?_
    args := ?_
    optionRead := ?_
    outR := ?_
    outW := ?_
    stack := ?_
    childStack := ?_
    separate := ?_
    childFree := ?_ }
  · simp only [ShellPrepare.ARM64.frame,ShellPrepare.ARM64.requestPtr,ShellPrepare.ARM64.output,ShellPrepare.ARM64.body,ShellPrepare.ARM64.scratch,ShellPrepare.ARM64.privateBytes,ShellPrepare.ARM64.owned,ShellPrepare.ARM64.inputs,h.stack,h.arg,h.out,h.resume]
    exact g.stackAlignment
  · simp only [ShellPrepare.ARM64.frame,ShellPrepare.ARM64.requestPtr,ShellPrepare.ARM64.output,ShellPrepare.ARM64.body,ShellPrepare.ARM64.scratch,ShellPrepare.ARM64.privateBytes,ShellPrepare.ARM64.owned,ShellPrepare.ARM64.inputs,h.stack,h.arg,h.out,h.resume]
    exact g.stackExtent
  · simp only [ShellPrepare.ARM64.frame,ShellPrepare.ARM64.requestPtr,ShellPrepare.ARM64.output,ShellPrepare.ARM64.body,ShellPrepare.ARM64.scratch,ShellPrepare.ARM64.privateBytes,ShellPrepare.ARM64.owned,ShellPrepare.ARM64.inputs,h.stack,h.arg,h.out,h.resume]
    exact exec _ _ g.returnExecutable
  · simp only [ShellPrepare.ARM64.frame,ShellPrepare.ARM64.requestPtr,ShellPrepare.ARM64.output,ShellPrepare.ARM64.body,ShellPrepare.ARM64.scratch,ShellPrepare.ARM64.privateBytes,ShellPrepare.ARM64.owned,ShellPrepare.ARM64.inputs,h.stack,h.arg,h.out,h.resume]
    exact g.returnAlignment
  · simp only [ShellPrepare.ARM64.frame,ShellPrepare.ARM64.requestPtr,ShellPrepare.ARM64.output,ShellPrepare.ARM64.body,ShellPrepare.ARM64.scratch,ShellPrepare.ARM64.privateBytes,ShellPrepare.ARM64.owned,ShellPrepare.ARM64.inputs,h.stack,h.arg,h.out,h.resume]
    exact g.returnOutside
  · simp only [ShellPrepare.ARM64.frame,ShellPrepare.ARM64.requestPtr,ShellPrepare.ARM64.output,ShellPrepare.ARM64.body,ShellPrepare.ARM64.scratch,ShellPrepare.ARM64.privateBytes,ShellPrepare.ARM64.owned,ShellPrepare.ARM64.inputs,h.stack,h.arg,h.out,h.resume]
    exact g.layout
  · simp only [ShellPrepare.ARM64.frame,ShellPrepare.ARM64.requestPtr,ShellPrepare.ARM64.output,ShellPrepare.ARM64.body,ShellPrepare.ARM64.scratch,ShellPrepare.ARM64.privateBytes,ShellPrepare.ARM64.owned,ShellPrepare.ARM64.inputs,h.stack,h.arg,h.out,h.resume]
    exact g.extent
  · simp only [ShellPrepare.ARM64.frame,ShellPrepare.ARM64.requestPtr,ShellPrepare.ARM64.output,ShellPrepare.ARM64.body,ShellPrepare.ARM64.scratch,ShellPrepare.ARM64.privateBytes,ShellPrepare.ARM64.owned,ShellPrepare.ARM64.inputs,h.stack,h.arg,h.out,h.resume]
    exact cmd
  · simp only [ShellPrepare.ARM64.frame,ShellPrepare.ARM64.requestPtr,ShellPrepare.ARM64.output,ShellPrepare.ARM64.body,ShellPrepare.ARM64.scratch,ShellPrepare.ARM64.privateBytes,ShellPrepare.ARM64.owned,ShellPrepare.ARM64.inputs,h.stack,h.arg,h.out,h.resume]
    exact g.sources
  · simp only [ShellPrepare.ARM64.frame,ShellPrepare.ARM64.requestPtr,ShellPrepare.ARM64.output,ShellPrepare.ARM64.body,ShellPrepare.ARM64.scratch,ShellPrepare.ARM64.privateBytes,ShellPrepare.ARM64.owned,ShellPrepare.ARM64.inputs,h.stack,h.arg,h.out,h.resume]
    exact g.outFree
  · simp only [ShellPrepare.ARM64.frame,ShellPrepare.ARM64.requestPtr,ShellPrepare.ARM64.output,ShellPrepare.ARM64.body,ShellPrepare.ARM64.scratch,ShellPrepare.ARM64.privateBytes,ShellPrepare.ARM64.owned,ShellPrepare.ARM64.inputs,h.stack,h.arg,h.out,h.resume]
    exact g.stackFree
  · simp only [ShellPrepare.ARM64.frame,ShellPrepare.ARM64.requestPtr,ShellPrepare.ARM64.output,ShellPrepare.ARM64.body,ShellPrepare.ARM64.scratch,ShellPrepare.ARM64.privateBytes,ShellPrepare.ARM64.owned,ShellPrepare.ARM64.inputs,h.stack,h.arg,h.out,h.resume]
    exact fun p hp => st.2.1 _ _ (g.args p hp)
  · simp only [ShellPrepare.ARM64.frame,ShellPrepare.ARM64.requestPtr,ShellPrepare.ARM64.output,ShellPrepare.ARM64.body,ShellPrepare.ARM64.scratch,ShellPrepare.ARM64.privateBytes,ShellPrepare.ARM64.owned,ShellPrepare.ARM64.inputs,h.stack,h.arg,h.out,h.resume]
    exact st.2.1 _ _ g.optionRead
  · simp only [ShellPrepare.ARM64.frame,ShellPrepare.ARM64.requestPtr,ShellPrepare.ARM64.output,ShellPrepare.ARM64.body,ShellPrepare.ARM64.scratch,ShellPrepare.ARM64.privateBytes,ShellPrepare.ARM64.owned,ShellPrepare.ARM64.inputs,h.stack,h.arg,h.out,h.resume]
    exact st.2.1 _ _ g.outR
  · simp only [ShellPrepare.ARM64.frame,ShellPrepare.ARM64.requestPtr,ShellPrepare.ARM64.output,ShellPrepare.ARM64.body,ShellPrepare.ARM64.scratch,ShellPrepare.ARM64.privateBytes,ShellPrepare.ARM64.owned,ShellPrepare.ARM64.inputs,h.stack,h.arg,h.out,h.resume]
    exact (st.2.2.1 _ _).trans g.outW
  · simp only [ShellPrepare.ARM64.frame,ShellPrepare.ARM64.requestPtr,ShellPrepare.ARM64.output,ShellPrepare.ARM64.body,ShellPrepare.ARM64.scratch,ShellPrepare.ARM64.privateBytes,ShellPrepare.ARM64.owned,ShellPrepare.ARM64.inputs,h.stack,h.arg,h.out,h.resume]
    exact fun j hj => ⟨st.2.1 _ _ (g.stack j hj).1,(st.2.2.1 _ _).trans (g.stack j hj).2⟩
  · simp only [ShellPrepare.ARM64.frame,ShellPrepare.ARM64.requestPtr,ShellPrepare.ARM64.output,ShellPrepare.ARM64.body,ShellPrepare.ARM64.scratch,ShellPrepare.ARM64.privateBytes,ShellPrepare.ARM64.owned,ShellPrepare.ARM64.inputs,h.stack,h.arg,h.out,h.resume]
    exact fun j hj => ⟨st.2.1 _ _ (g.childStack j hj).1,(st.2.2.1 _ _).trans (g.childStack j hj).2⟩
  · simp only [ShellPrepare.ARM64.frame,ShellPrepare.ARM64.requestPtr,ShellPrepare.ARM64.output,ShellPrepare.ARM64.body,ShellPrepare.ARM64.scratch,ShellPrepare.ARM64.privateBytes,ShellPrepare.ARM64.owned,ShellPrepare.ARM64.inputs,h.stack,h.arg,h.out,h.resume]
    exact g.separate
  · simp only [ShellPrepare.ARM64.frame,ShellPrepare.ARM64.requestPtr,ShellPrepare.ARM64.output,ShellPrepare.ARM64.body,ShellPrepare.ARM64.scratch,ShellPrepare.ARM64.privateBytes,ShellPrepare.ARM64.owned,ShellPrepare.ARM64.inputs,h.stack,h.arg,h.out,h.resume]
    exact g.childFree

end Libp2p.ShellAcceptOne.ARM64.MacOS
