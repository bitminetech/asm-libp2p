import Models.ShellBindARM64MacOSService
import Proofs.ShellBindARM64MacOSSocketArgs
import Proofs.ShellBindARM64MacOSOptionArgs
import Proofs.ShellBindARM64MacOSErrorArgs
import Proofs.ShellBindARM64MacOSBridge
namespace Libp2p.ShellBind.ARM64.MacOS
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable readWordWrite)
open SeenFind (subrange)
set_option maxRecDepth 16000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
variable {b : Word} {s t u v : State} {m n : Memory}


variable {q : Request}

theorem v6Ready (e : Boundary b s q) (safe : Stable (owned s q) s.mem u.mem)
    (ip : u.pc = v6PC b) (live : u.status = .Running) (stk : u.sp = frame s)
    (ret : u.readReg64 .lr = v6Ret b) :
    Native b (v6PC b) (v6Ret b) u := by
  have permission := e.v6Code
  have exec (p : Word) (n : Nat) (g : s.mem.canExec p n = true) : u.mem.canExec p n = true := by
    unfold Memory.canExec at *
    induction n generalizing p with
    | zero => exact g
    | succ n ih =>
      simp only [Memory.allPerm,Bool.and_eq_true,safe.1] at g ⊢
      exact ⟨g.1,ih _ g.2⟩
  refine ⟨ip,live,by rw [stk];exact aligned e,by rw [ip];exact exec _ _ permission,ret⟩



theorem recvBufReady (e : Boundary b s q) (safe : Stable (owned s q) s.mem u.mem)
    (ip : u.pc = recvBufPC b) (live : u.status = .Running) (stk : u.sp = frame s)
    (ret : u.readReg64 .lr = recvBufRet b) :
    Native b (recvBufPC b) (recvBufRet b) u := by
  have permission := e.recvBufCode
  have exec (p : Word) (n : Nat) (g : s.mem.canExec p n = true) : u.mem.canExec p n = true := by
    unfold Memory.canExec at *
    induction n generalizing p with
    | zero => exact g
    | succ n ih =>
      simp only [Memory.allPerm,Bool.and_eq_true,safe.1] at g ⊢
      exact ⟨g.1,ih _ g.2⟩
  refine ⟨ip,live,by rw [stk];exact aligned e,by rw [ip];exact exec _ _ permission,ret⟩



theorem sendBufReady (e : Boundary b s q) (safe : Stable (owned s q) s.mem u.mem)
    (ip : u.pc = sendBufPC b) (live : u.status = .Running) (stk : u.sp = frame s)
    (ret : u.readReg64 .lr = sendBufRet b) :
    Native b (sendBufPC b) (sendBufRet b) u := by
  have permission := e.sendBufCode
  have exec (p : Word) (n : Nat) (g : s.mem.canExec p n = true) : u.mem.canExec p n = true := by
    unfold Memory.canExec at *
    induction n generalizing p with
    | zero => exact g
    | succ n ih =>
      simp only [Memory.allPerm,Bool.and_eq_true,safe.1] at g ⊢
      exact ⟨g.1,ih _ g.2⟩
  refine ⟨ip,live,by rw [stk];exact aligned e,by rw [ip];exact exec _ _ permission,ret⟩



theorem bindSocketReady (e : Boundary b s q) (safe : Stable (owned s q) s.mem u.mem)
    (ip : u.pc = bindSocketPC b) (live : u.status = .Running) (stk : u.sp = frame s)
    (ret : u.readReg64 .lr = bindSocketRet b) :
    Native b (bindSocketPC b) (bindSocketRet b) u := by
  have permission := e.bindSocketCode
  have exec (p : Word) (n : Nat) (g : s.mem.canExec p n = true) : u.mem.canExec p n = true := by
    unfold Memory.canExec at *
    induction n generalizing p with
    | zero => exact g
    | succ n ih =>
      simp only [Memory.allPerm,Bool.and_eq_true,safe.1] at g ⊢
      exact ⟨g.1,ih _ g.2⟩
  refine ⟨ip,live,by rw [stk];exact aligned e,by rw [ip];exact exec _ _ permission,ret⟩



theorem localNameReady (e : Boundary b s q) (safe : Stable (owned s q) s.mem u.mem)
    (ip : u.pc = localNamePC b) (live : u.status = .Running) (stk : u.sp = frame s)
    (ret : u.readReg64 .lr = localNameRet b) :
    Native b (localNamePC b) (localNameRet b) u := by
  have permission := e.localNameCode
  have exec (p : Word) (n : Nat) (g : s.mem.canExec p n = true) : u.mem.canExec p n = true := by
    unfold Memory.canExec at *
    induction n generalizing p with
    | zero => exact g
    | succ n ih =>
      simp only [Memory.allPerm,Bool.and_eq_true,safe.1] at g ⊢
      exact ⟨g.1,ih _ g.2⟩
  refine ⟨ip,live,by rw [stk];exact aligned e,by rw [ip];exact exec _ _ permission,ret⟩



theorem lastErrorReady (e : Boundary b s q) (safe : Stable (owned s q) s.mem u.mem)
    (ip : u.pc = lastErrorPC b) (live : u.status = .Running) (stk : u.sp = frame s)
    (ret : u.readReg64 .lr = lastErrorRet b) :
    Native b (lastErrorPC b) (lastErrorRet b) u := by
  have permission := e.lastErrorCode
  have exec (p : Word) (n : Nat) (g : s.mem.canExec p n = true) : u.mem.canExec p n = true := by
    unfold Memory.canExec at *
    induction n generalizing p with
    | zero => exact g
    | succ n ih =>
      simp only [Memory.allPerm,Bool.and_eq_true,safe.1] at g ⊢
      exact ⟨g.1,ih _ g.2⟩
  refine ⟨ip,live,by rw [stk];exact aligned e,by rw [ip];exact exec _ _ permission,ret⟩



theorem closeSocketReady (e : Boundary b s q) (safe : Stable (owned s q) s.mem u.mem)
    (ip : u.pc = closeSocketPC b) (live : u.status = .Running) (stk : u.sp = frame s)
    (ret : u.readReg64 .lr = closeSocketRet b) :
    Native b (closeSocketPC b) (closeSocketRet b) u := by
  have permission := e.closeSocketCode
  have exec (p : Word) (n : Nat) (g : s.mem.canExec p n = true) : u.mem.canExec p n = true := by
    unfold Memory.canExec at *
    induction n generalizing p with
    | zero => exact g
    | succ n ih =>
      simp only [Memory.allPerm,Bool.and_eq_true,safe.1] at g ⊢
      exact ⟨g.1,ih _ g.2⟩
  refine ⟨ip,live,by rw [stk];exact aligned e,by rw [ip];exact exec _ _ permission,ret⟩




theorem openSocketWords (b : Word) (s : State) (q : Request) (m : Memory) :
    (openSocketMem b s q m).read64 (frame s+96) = family .macos q ∧
    (openSocketMem b s q m).read64 (frame s+104) = 4 ∧
    (openSocketMem b s q m).read64 (frame s+112) = 4 ∧
    (openSocketMem b s q m).read64 (frame s+120) = 2 ∧
    (openSocketMem b s q m).read64 (frame s+128) = 1 := by
  have r96_104 := skipWord (frame s) 96 104 (by decide) (by decide) (by decide)
  have r96_112 := skipWord (frame s) 96 112 (by decide) (by decide) (by decide)
  have r96_120 := skipWord (frame s) 96 120 (by decide) (by decide) (by decide)
  have r96_128 := skipWord (frame s) 96 128 (by decide) (by decide) (by decide)
  have r104_112 := skipWord (frame s) 104 112 (by decide) (by decide) (by decide)
  have r104_120 := skipWord (frame s) 104 120 (by decide) (by decide) (by decide)
  have r104_128 := skipWord (frame s) 104 128 (by decide) (by decide) (by decide)
  have r112_120 := skipWord (frame s) 112 120 (by decide) (by decide) (by decide)
  have r112_128 := skipWord (frame s) 112 128 (by decide) (by decide) (by decide)
  have r120_128 := skipWord (frame s) 120 128 (by decide) (by decide) (by decide)
  simp [word] at r96_104 r96_112 r96_120 r96_128 r104_112 r104_120 r104_128 r112_120 r112_128 r120_128
  simp [openSocketMem,store,word,BitVec.add_assoc,readWordWrite,openSocketMem1,openSocketMem2,openSocketMem3,openSocketMem4,openSocketMem5,r96_104,r96_112,r96_120,r96_128,r104_112,r104_120,r104_128,r112_120,r112_128,r120_128] at ⊢

theorem v6Words (b : Word) (s : State) (q : Request) (m : Memory) :
    (v6Mem b s q m).read64 (frame s+200) = 1 := by
  simp [v6Mem,store,word,BitVec.add_assoc,readWordWrite,v6Mem1] at ⊢

theorem recvBufWords (b : Word) (s : State) (q : Request) (m : Memory) :
    (recvBufMem b s q m).read64 (frame s+200) = 4194304 := by
  simp [recvBufMem,store,word,BitVec.add_assoc,readWordWrite,recvBufMem1] at ⊢

theorem sendBufWords (b : Word) (s : State) (q : Request) (m : Memory) :
    (sendBufMem b s q m).read64 (frame s+200) = 4194304 := by
  simp [sendBufMem,store,word,BitVec.add_assoc,readWordWrite,sendBufMem1] at ⊢

theorem localNameWords (b : Word) (s : State) (q : Request) (m : Memory) :
    (localNameMem b s q m).read64 (frame s+192) = 128 := by
  simp [localNameMem,store,word,BitVec.add_assoc,readWordWrite,localNameMem1] at ⊢

theorem openBoundary (service : ServiceMap b s q)
    (safe : Stable (owned s q) s.mem u.mem) (args : ReadyArgs s u)
    (stk : u.sp = frame s) (ret : u.readReg64 .lr = openSocketRet b)
    (live : u.status = .Running) (ip : u.pc = openSocketPC b)
    (mem : u.mem = openSocketMem b s q m) :
    ShellUdpSocket.ARM64.MacOS.Boundary q.errnoCell (openSocketPC b) u ∧ ShellUdpSocket.ARM64.MacOS.family u = family .macos q := by
  have g := service.grant u safe args stk ret
  have vals := openSocketWords b s q m
  rw [← mem] at vals
  obtain ⟨dom,commands⟩ := vals
  have first : ShellUdpSocket.ARM64.MacOS.context u = frame s+96 := args
  have identity : ShellUdpSocket.ARM64.MacOS.family u = family .macos q := by
    rw [ShellUdpSocket.ARM64.MacOS.family,first]
    exact dom

  have flags : u.mem.read64 (ShellUdpSocket.ARM64.MacOS.context u+8) = 4 ∧
      u.mem.read64 (ShellUdpSocket.ARM64.MacOS.context u+16) = 4 ∧
      u.mem.read64 (ShellUdpSocket.ARM64.MacOS.context u+24) = 2 ∧
      u.mem.read64 (ShellUdpSocket.ARM64.MacOS.context u+32) = 1 := by
    simpa [first,BitVec.add_assoc] using commands
  exact ⟨⟨g.code,
    ip,
    live,
    g.codeExtent,
    g.stackAlignment,
    g.stackExtent,
    g.returnExecutable,
    g.returnAlignment,
    g.returnOutside,
    g.placement,
    g.openCode,
    g.openAlign,
    g.openExtent,
    g.errorCode,
    g.errorAlign,
    g.errorExtent,
    g.closeCode,
    g.closeAlign,
    g.closeExtent,
    g.setup,
    g.setupFree,
    g.aligned,
    g.extent,
    g.independent,
    g.stackFree,
    flags,
    g.sources,
    g.errnoAlignment,
    g.errnoExtent,
    g.errnoRead,
    g.errnoFree,
    g.childFree,
    g.contextR,
    g.contextW,
    g.stack,
    g.separate⟩,identity⟩

end Libp2p.ShellBind.ARM64.MacOS
