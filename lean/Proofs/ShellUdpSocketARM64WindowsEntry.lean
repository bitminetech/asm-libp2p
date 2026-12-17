import Proofs.ShellUdpSocketARM64WindowsMemory
namespace Libp2p.ShellUdpSocket.ARM64.Windows
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable readWordWrite)
open SeenFind (subrange)
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
variable {b : Word} {s t u v : State} {m n : Memory} {fd : Word} {err : Code}

structure AtSetup (b : Word) (s : State) (u : State) (fd : Word) : Prop where
  pc : u.pc = SetupPC b
  live : u.status = .Running
  keep : Retained s u
  stack : u.sp = frame s
  stored : Stored s u.mem fd
  arg : u.readReg64 .x0 = context s
  resume : u.readReg64 .lr = SetupRet b

theorem AtSetup.area (h : AtSetup b s u fd) (p : Word) (h₁ : ShellNonblock.ARM64.privateBytes u p) : work s p := by
  have z : Setup.privateBytes s p := by
    simp only [ShellNonblock.ARM64.frame,ShellNonblock.ARM64.field,ShellNonblock.ARM64.privateBytes,h.stack,h.arg,h.resume] at h₁
    exact h₁
  exact .inl z

theorem enterSetup (e : Boundary b s) (h : AtSetup b s u fd) :
    ShellNonblock.ARM64.Boundary (SetupPC b) u := by
  have st := h.stored.1.1
  have g := e.setup
  have exec (p : Word) (k : Nat) (hx : s.mem.canExec p k = true) : u.mem.canExec p k = true := by
    unfold Memory.canExec at *
    induction k generalizing p with
    | zero => exact hx
    | succ k ih =>
      simp only [Memory.allPerm,Bool.and_eq_true,st.1] at hx ⊢
      exact ⟨hx.1,ih _ hx.2⟩
  refine {
    code := ShellNonblock.ARM64.image_transport g.code fun j => st.2.2.2 _ fun hit => (e.setupFree _ hit).1 ⟨j,rfl⟩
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
    context := ?_
    aligned := ?_
    fieldR := ?_
    stack := ?_
    separate := ?_
    independent := ?_ }
  · simp only [ShellNonblock.ARM64.frame,ShellNonblock.ARM64.field,ShellNonblock.ARM64.privateBytes,h.stack,h.arg,h.resume]
    exact g.stackAlignment
  · simp only [ShellNonblock.ARM64.frame,ShellNonblock.ARM64.field,ShellNonblock.ARM64.privateBytes,h.stack,h.arg,h.resume]
    exact g.stackExtent
  · simp only [ShellNonblock.ARM64.frame,ShellNonblock.ARM64.field,ShellNonblock.ARM64.privateBytes,h.stack,h.arg,h.resume]
    exact exec _ _ g.returnExecutable
  · simp only [ShellNonblock.ARM64.frame,ShellNonblock.ARM64.field,ShellNonblock.ARM64.privateBytes,h.stack,h.arg,h.resume]
    exact g.returnAlignment
  · simp only [ShellNonblock.ARM64.frame,ShellNonblock.ARM64.field,ShellNonblock.ARM64.privateBytes,h.stack,h.arg,h.resume]
    exact g.returnOutside
  · simp only [ShellNonblock.ARM64.frame,ShellNonblock.ARM64.field,ShellNonblock.ARM64.privateBytes,h.stack,h.arg,h.resume]
    exact g.bounds
  · simp only [ShellNonblock.ARM64.frame,ShellNonblock.ARM64.field,ShellNonblock.ARM64.privateBytes,h.stack,h.arg,h.resume]
    exact g.aligned
  · simp only [ShellNonblock.ARM64.frame,ShellNonblock.ARM64.field,ShellNonblock.ARM64.privateBytes,h.stack,h.arg,h.resume]
    exact st.2.1 _ _ g.fieldR
  · simp only [ShellNonblock.ARM64.frame,ShellNonblock.ARM64.field,ShellNonblock.ARM64.privateBytes,h.stack,h.arg,h.resume]
    exact fun j hj => ⟨st.2.1 _ _ (g.stack j hj).1,(st.2.2.1 _ _).trans (g.stack j hj).2⟩
  · simp only [ShellNonblock.ARM64.frame,ShellNonblock.ARM64.field,ShellNonblock.ARM64.privateBytes,h.stack,h.arg,h.resume]
    exact g.separate
  · simp only [ShellNonblock.ARM64.frame,ShellNonblock.ARM64.field,ShellNonblock.ARM64.privateBytes,h.stack,h.arg,h.resume]
    exact g.independent

structure AtReset (b : Word) (s : State) (u : State) (fd : Word) : Prop where
  pc : u.pc = ResetPC b
  live : u.status = .Running
  keep : Retained s u
  stack : u.sp = frame s
  stored : Stored s u.mem fd
  arg : u.readReg64 .x0 = context s
  resume : u.readReg64 .lr = ResetRet b

theorem AtReset.area (h : AtReset b s u fd) (p : Word) (h₁ : ShellNoConnreset.ARM64.privateBytes u p) : work s p := by
  have z : Reset.privateBytes s p := by
    simp only [ShellNoConnreset.ARM64.frame,ShellNoConnreset.ARM64.field,ShellNoConnreset.ARM64.privateBytes,h.stack,h.arg,h.resume] at h₁
    exact h₁
  exact .inr z

theorem enterReset (e : Boundary b s) (h : AtReset b s u fd) :
    ShellNoConnreset.ARM64.Boundary (ResetPC b) u := by
  have st := h.stored.1.1
  have g := e.reset
  have exec (p : Word) (k : Nat) (hx : s.mem.canExec p k = true) : u.mem.canExec p k = true := by
    unfold Memory.canExec at *
    induction k generalizing p with
    | zero => exact hx
    | succ k ih =>
      simp only [Memory.allPerm,Bool.and_eq_true,st.1] at hx ⊢
      exact ⟨hx.1,ih _ hx.2⟩
  refine {
    code := ShellNoConnreset.ARM64.image_transport g.code fun j => st.2.2.2 _ fun hit => (e.resetFree _ hit).1 ⟨j,rfl⟩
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
    context := ?_
    aligned := ?_
    fieldR := ?_
    stack := ?_
    separate := ?_
    independent := ?_ }
  · simp only [ShellNoConnreset.ARM64.frame,ShellNoConnreset.ARM64.field,ShellNoConnreset.ARM64.privateBytes,h.stack,h.arg,h.resume]
    exact g.stackAlignment
  · simp only [ShellNoConnreset.ARM64.frame,ShellNoConnreset.ARM64.field,ShellNoConnreset.ARM64.privateBytes,h.stack,h.arg,h.resume]
    exact g.stackExtent
  · simp only [ShellNoConnreset.ARM64.frame,ShellNoConnreset.ARM64.field,ShellNoConnreset.ARM64.privateBytes,h.stack,h.arg,h.resume]
    exact exec _ _ g.returnExecutable
  · simp only [ShellNoConnreset.ARM64.frame,ShellNoConnreset.ARM64.field,ShellNoConnreset.ARM64.privateBytes,h.stack,h.arg,h.resume]
    exact g.returnAlignment
  · simp only [ShellNoConnreset.ARM64.frame,ShellNoConnreset.ARM64.field,ShellNoConnreset.ARM64.privateBytes,h.stack,h.arg,h.resume]
    exact g.returnOutside
  · simp only [ShellNoConnreset.ARM64.frame,ShellNoConnreset.ARM64.field,ShellNoConnreset.ARM64.privateBytes,h.stack,h.arg,h.resume]
    exact g.bounds
  · simp only [ShellNoConnreset.ARM64.frame,ShellNoConnreset.ARM64.field,ShellNoConnreset.ARM64.privateBytes,h.stack,h.arg,h.resume]
    exact g.aligned
  · simp only [ShellNoConnreset.ARM64.frame,ShellNoConnreset.ARM64.field,ShellNoConnreset.ARM64.privateBytes,h.stack,h.arg,h.resume]
    exact st.2.1 _ _ g.fieldR
  · simp only [ShellNoConnreset.ARM64.frame,ShellNoConnreset.ARM64.field,ShellNoConnreset.ARM64.privateBytes,h.stack,h.arg,h.resume]
    exact fun j hj => ⟨st.2.1 _ _ (g.stack j hj).1,(st.2.2.1 _ _).trans (g.stack j hj).2⟩
  · simp only [ShellNoConnreset.ARM64.frame,ShellNoConnreset.ARM64.field,ShellNoConnreset.ARM64.privateBytes,h.stack,h.arg,h.resume]
    exact g.separate
  · simp only [ShellNoConnreset.ARM64.frame,ShellNoConnreset.ARM64.field,ShellNoConnreset.ARM64.privateBytes,h.stack,h.arg,h.resume]
    exact g.independent

end Libp2p.ShellUdpSocket.ARM64.Windows
