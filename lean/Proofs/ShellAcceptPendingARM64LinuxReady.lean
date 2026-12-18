import Proofs.ShellAcceptPendingARM64LinuxArea
namespace Libp2p.ShellAcceptPending.ARM64.Linux
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable readWordWrite)
open SeenFind (subrange)
set_option maxRecDepth 16000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
variable {b : Word} {s t u v : State} {m n : Memory}


variable {q : Request}

theorem nativeReady (e : Boundary b s q) (safe : Stable (owned s q) s.mem u.mem)
    (ip : u.pc = api b) (live : u.status = .Running) (stk : u.sp = frame s)
    (ret : u.pc+4 = resume b) :
    Native b (api b) (resume b) u := by
  have permission := e.apiCode
  have exec (p : Word) (n : Nat) (g : s.mem.canExec p n = true) : u.mem.canExec p n = true := by
    unfold Memory.canExec at *
    induction n generalizing p with
    | zero => exact g
    | succ n ih =>
      simp only [Memory.allPerm,Bool.and_eq_true,safe.1] at g ⊢
      exact ⟨g.1,ih _ g.2⟩
  refine ⟨ip,live,by rw [stk];exact aligned e,by rw [ip];exact exec _ _ permission,ret,?_⟩
  rw [ip]
  exact fetch_instruction (loaded e safe) ⟨43,by decide⟩


theorem acceptReady (e : Boundary b s q) (safe : Stable (owned s q) s.mem u.mem)
    (ip : u.pc = acceptPC b) (live : u.status = .Running) (stk : u.sp = frame s)
    (ret : u.pc+4 = acceptRet b) :
    Native b (acceptPC b) (acceptRet b) u := by
  have permission := e.openCode
  have exec (p : Word) (n : Nat) (g : s.mem.canExec p n = true) : u.mem.canExec p n = true := by
    unfold Memory.canExec at *
    induction n generalizing p with
    | zero => exact g
    | succ n ih =>
      simp only [Memory.allPerm,Bool.and_eq_true,safe.1] at g ⊢
      exact ⟨g.1,ih _ g.2⟩
  refine ⟨ip,live,by rw [stk];exact aligned e,by rw [ip];exact exec _ _ permission,ret,?_⟩
  rw [ip]
  exact fetch_instruction (loaded e safe) ⟨33,by decide⟩



theorem acceptWords (s : State) (q : Request) (m : Memory) (back : Word) :
    (outgoing s (acceptMem s q m) back).read64 (desc s+128) = 128 := by
  simp [outgoing,acceptMem,store,word,desc,BitVec.add_assoc,readWordWrite,acceptMem1]

theorem optionWords (s : State) (q : Request) (m : Memory) (back : Word) :
    (outgoing s (optionMem s q m) back).read64 (frame s+200) = 1 := by
  simp [outgoing,optionMem,store,word,desc,BitVec.add_assoc,readWordWrite,optionMem1]

end Libp2p.ShellAcceptPending.ARM64.Linux
