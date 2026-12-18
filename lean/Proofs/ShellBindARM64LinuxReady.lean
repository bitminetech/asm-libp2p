import Models.ShellBindARM64LinuxService
import Proofs.ShellBindARM64LinuxSocketArgs
import Proofs.ShellBindARM64LinuxOptionArgs
import Proofs.ShellBindARM64LinuxErrorArgs
import Proofs.ShellBindARM64LinuxBridge
namespace Libp2p.ShellBind.ARM64.Linux
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable readWordWrite)
open SeenFind (subrange)
set_option maxRecDepth 16000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
variable {b : Word} {s t u v : State} {m n : Memory}


variable {q : Request}

theorem openSocketReady (e : Boundary b s q) (safe : Stable (owned s q) s.mem u.mem)
    (ip : u.pc = openSocketPC b) (live : u.status = .Running) (stk : u.sp = frame s)
    (ret : u.pc+4 = openSocketRet b) :
    Native b (openSocketPC b) (openSocketRet b) u := by
  have permission := e.openSocketCode
  have exec (p : Word) (n : Nat) (g : s.mem.canExec p n = true) : u.mem.canExec p n = true := by
    unfold Memory.canExec at *
    induction n generalizing p with
    | zero => exact g
    | succ n ih =>
      simp only [Memory.allPerm,Bool.and_eq_true,safe.1] at g ⊢
      exact ⟨g.1,ih _ g.2⟩
  refine ⟨ip,live,by rw [stk];exact aligned e,by rw [ip];exact exec _ _ permission,ret,?_⟩
  rw [ip]
  exact fetch_instruction (loaded e safe) ⟨25,by decide⟩


theorem v6Ready (e : Boundary b s q) (safe : Stable (owned s q) s.mem u.mem)
    (ip : u.pc = v6PC b) (live : u.status = .Running) (stk : u.sp = frame s)
    (ret : u.pc+4 = v6Ret b) :
    Native b (v6PC b) (v6Ret b) u := by
  have permission := e.v6Code
  have exec (p : Word) (n : Nat) (g : s.mem.canExec p n = true) : u.mem.canExec p n = true := by
    unfold Memory.canExec at *
    induction n generalizing p with
    | zero => exact g
    | succ n ih =>
      simp only [Memory.allPerm,Bool.and_eq_true,safe.1] at g ⊢
      exact ⟨g.1,ih _ g.2⟩
  refine ⟨ip,live,by rw [stk];exact aligned e,by rw [ip];exact exec _ _ permission,ret,?_⟩
  rw [ip]
  exact fetch_instruction (loaded e safe) ⟨39,by decide⟩


theorem recvBufReady (e : Boundary b s q) (safe : Stable (owned s q) s.mem u.mem)
    (ip : u.pc = recvBufPC b) (live : u.status = .Running) (stk : u.sp = frame s)
    (ret : u.pc+4 = recvBufRet b) :
    Native b (recvBufPC b) (recvBufRet b) u := by
  have permission := e.recvBufCode
  have exec (p : Word) (n : Nat) (g : s.mem.canExec p n = true) : u.mem.canExec p n = true := by
    unfold Memory.canExec at *
    induction n generalizing p with
    | zero => exact g
    | succ n ih =>
      simp only [Memory.allPerm,Bool.and_eq_true,safe.1] at g ⊢
      exact ⟨g.1,ih _ g.2⟩
  refine ⟨ip,live,by rw [stk];exact aligned e,by rw [ip];exact exec _ _ permission,ret,?_⟩
  rw [ip]
  exact fetch_instruction (loaded e safe) ⟨48,by decide⟩


theorem sendBufReady (e : Boundary b s q) (safe : Stable (owned s q) s.mem u.mem)
    (ip : u.pc = sendBufPC b) (live : u.status = .Running) (stk : u.sp = frame s)
    (ret : u.pc+4 = sendBufRet b) :
    Native b (sendBufPC b) (sendBufRet b) u := by
  have permission := e.sendBufCode
  have exec (p : Word) (n : Nat) (g : s.mem.canExec p n = true) : u.mem.canExec p n = true := by
    unfold Memory.canExec at *
    induction n generalizing p with
    | zero => exact g
    | succ n ih =>
      simp only [Memory.allPerm,Bool.and_eq_true,safe.1] at g ⊢
      exact ⟨g.1,ih _ g.2⟩
  refine ⟨ip,live,by rw [stk];exact aligned e,by rw [ip];exact exec _ _ permission,ret,?_⟩
  rw [ip]
  exact fetch_instruction (loaded e safe) ⟨57,by decide⟩


theorem bindSocketReady (e : Boundary b s q) (safe : Stable (owned s q) s.mem u.mem)
    (ip : u.pc = bindSocketPC b) (live : u.status = .Running) (stk : u.sp = frame s)
    (ret : u.pc+4 = bindSocketRet b) :
    Native b (bindSocketPC b) (bindSocketRet b) u := by
  have permission := e.bindSocketCode
  have exec (p : Word) (n : Nat) (g : s.mem.canExec p n = true) : u.mem.canExec p n = true := by
    unfold Memory.canExec at *
    induction n generalizing p with
    | zero => exact g
    | succ n ih =>
      simp only [Memory.allPerm,Bool.and_eq_true,safe.1] at g ⊢
      exact ⟨g.1,ih _ g.2⟩
  refine ⟨ip,live,by rw [stk];exact aligned e,by rw [ip];exact exec _ _ permission,ret,?_⟩
  rw [ip]
  exact fetch_instruction (loaded e safe) ⟨66,by decide⟩


theorem localNameReady (e : Boundary b s q) (safe : Stable (owned s q) s.mem u.mem)
    (ip : u.pc = localNamePC b) (live : u.status = .Running) (stk : u.sp = frame s)
    (ret : u.pc+4 = localNameRet b) :
    Native b (localNamePC b) (localNameRet b) u := by
  have permission := e.localNameCode
  have exec (p : Word) (n : Nat) (g : s.mem.canExec p n = true) : u.mem.canExec p n = true := by
    unfold Memory.canExec at *
    induction n generalizing p with
    | zero => exact g
    | succ n ih =>
      simp only [Memory.allPerm,Bool.and_eq_true,safe.1] at g ⊢
      exact ⟨g.1,ih _ g.2⟩
  refine ⟨ip,live,by rw [stk];exact aligned e,by rw [ip];exact exec _ _ permission,ret,?_⟩
  rw [ip]
  exact fetch_instruction (loaded e safe) ⟨75,by decide⟩


theorem closeSocketReady (e : Boundary b s q) (safe : Stable (owned s q) s.mem u.mem)
    (ip : u.pc = closeSocketPC b) (live : u.status = .Running) (stk : u.sp = frame s)
    (ret : u.pc+4 = closeSocketRet b) :
    Native b (closeSocketPC b) (closeSocketRet b) u := by
  have permission := e.closeSocketCode
  have exec (p : Word) (n : Nat) (g : s.mem.canExec p n = true) : u.mem.canExec p n = true := by
    unfold Memory.canExec at *
    induction n generalizing p with
    | zero => exact g
    | succ n ih =>
      simp only [Memory.allPerm,Bool.and_eq_true,safe.1] at g ⊢
      exact ⟨g.1,ih _ g.2⟩
  refine ⟨ip,live,by rw [stk];exact aligned e,by rw [ip];exact exec _ _ permission,ret,?_⟩
  rw [ip]
  exact fetch_instruction (loaded e safe) ⟨95,by decide⟩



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

end Libp2p.ShellBind.ARM64.Linux
