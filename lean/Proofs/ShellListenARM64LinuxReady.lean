import Models.ShellListenARM64LinuxService
import Proofs.ShellListenARM64LinuxSocketArgs
import Proofs.ShellListenARM64LinuxOptionArgs
import Proofs.ShellListenARM64LinuxErrorArgs
import Proofs.ShellListenARM64LinuxBridge
namespace Libp2p.ShellListen.ARM64.Linux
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


theorem listenOptReady (e : Boundary b s q) (safe : Stable (owned s q) s.mem u.mem)
    (ip : u.pc = listenOptPC b) (live : u.status = .Running) (stk : u.sp = frame s)
    (ret : u.pc+4 = listenOptRet b) :
    Native b (listenOptPC b) (listenOptRet b) u := by
  have permission := e.listenOptCode
  have exec (p : Word) (n : Nat) (g : s.mem.canExec p n = true) : u.mem.canExec p n = true := by
    unfold Memory.canExec at *
    induction n generalizing p with
    | zero => exact g
    | succ n ih =>
      simp only [Memory.allPerm,Bool.and_eq_true,safe.1] at g ⊢
      exact ⟨g.1,ih _ g.2⟩
  refine ⟨ip,live,by rw [stk];exact aligned e,by rw [ip];exact exec _ _ permission,ret,?_⟩
  rw [ip]
  exact fetch_instruction (loaded e safe) ⟨37,by decide⟩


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
  exact fetch_instruction (loaded e safe) ⟨48,by decide⟩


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
  exact fetch_instruction (loaded e safe) ⟨57,by decide⟩


theorem listenSocketReady (e : Boundary b s q) (safe : Stable (owned s q) s.mem u.mem)
    (ip : u.pc = listenSocketPC b) (live : u.status = .Running) (stk : u.sp = frame s)
    (ret : u.pc+4 = listenSocketRet b) :
    Native b (listenSocketPC b) (listenSocketRet b) u := by
  have permission := e.listenSocketCode
  have exec (p : Word) (n : Nat) (g : s.mem.canExec p n = true) : u.mem.canExec p n = true := by
    unfold Memory.canExec at *
    induction n generalizing p with
    | zero => exact g
    | succ n ih =>
      simp only [Memory.allPerm,Bool.and_eq_true,safe.1] at g ⊢
      exact ⟨g.1,ih _ g.2⟩
  refine ⟨ip,live,by rw [stk];exact aligned e,by rw [ip];exact exec _ _ permission,ret,?_⟩
  rw [ip]
  exact fetch_instruction (loaded e safe) ⟨63,by decide⟩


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
  exact fetch_instruction (loaded e safe) ⟨72,by decide⟩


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
  exact fetch_instruction (loaded e safe) ⟨91,by decide⟩



theorem listenOptWords (b : Word) (s : State) (q : Request) (m : Memory) :
    (listenOptMem b s q m).read64 (frame s+200) = 1 := by
  simp [listenOptMem,store,word,BitVec.add_assoc,readWordWrite,listenOptMem1] at ⊢

theorem v6Words (b : Word) (s : State) (q : Request) (m : Memory) :
    (v6Mem b s q m).read64 (frame s+200) = 1 := by
  simp [v6Mem,store,word,BitVec.add_assoc,readWordWrite,v6Mem1] at ⊢

theorem localNameWords (b : Word) (s : State) (q : Request) (m : Memory) :
    (localNameMem b s q m).read64 (frame s+192) = 128 := by
  simp [localNameMem,store,word,BitVec.add_assoc,readWordWrite,localNameMem1] at ⊢

end Libp2p.ShellListen.ARM64.Linux
