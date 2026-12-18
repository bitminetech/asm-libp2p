import Proofs.ShellAcceptPendingARM64WindowsArea
namespace Libp2p.ShellAcceptPending.ARM64.Windows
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
    (ret : u.readReg64 .lr = resume b) :
    Native b (api b) (resume b) u := by
  have permission := e.apiCode
  have exec (p : Word) (n : Nat) (g : s.mem.canExec p n = true) : u.mem.canExec p n = true := by
    unfold Memory.canExec at *
    induction n generalizing p with
    | zero => exact g
    | succ n ih =>
      simp only [Memory.allPerm,Bool.and_eq_true,safe.1] at g ⊢
      exact ⟨g.1,ih _ g.2⟩
  refine ⟨ip,live,by rw [stk];exact aligned e,by rw [ip];exact exec _ _ permission,ret⟩



theorem acceptWords (s : State) (q : Request) (m : Memory) (back : Word) :
    (outgoing s (acceptMem s q m) back).read64 (desc s+128) = 128 ∧
    (outgoing s (acceptMem s q m) back).read64 (desc s+136) = q.listener := by
  have r192_200 := skipWord (frame s) 192 200 (by decide) (by decide) (by decide)
  simp [word] at r192_200
  simp [outgoing,acceptMem,store,word,desc,BitVec.add_assoc,readWordWrite,acceptMem1,acceptMem2,r192_200]

theorem optionWords (s : State) (q : Request) (m : Memory) (back : Word) :
    (outgoing s (optionMem s q m) back).read64 (frame s+200) = 1 := by
  simp [outgoing,optionMem,store,word,desc,BitVec.add_assoc,readWordWrite,optionMem1]

theorem openBoundary (service : ServiceMap b s q)
    (safe : Stable (owned s q) s.mem u.mem) (args : ReadyArgs s q u)
    (stk : u.sp = frame s) (ret : u.readReg64 .lr = acceptRet b)
    (live : u.status = .Running) (ip : u.pc = acceptPC b)
    (mem : u.mem = outgoing s (acceptMem s q m) (acceptRet b)) :
    ShellAcceptOne.ARM64.Windows.Boundary (acceptPC b) u ∧ ShellAcceptOne.ARM64.Windows.listener u = q.listener := by
  have g := service.grant u safe args stk ret
  have vals := acceptWords s q m (acceptRet b)
  rw [← mem] at vals
  obtain ⟨cap,listener⟩ := vals
  have first : ShellAcceptOne.ARM64.Windows.context u = desc s+136 := args.1
  have length : ShellAcceptOne.ARM64.Windows.lengthPtr u = desc s+128 := args.2.2
  have identity : ShellAcceptOne.ARM64.Windows.listener u = q.listener := by
    rw [ShellAcceptOne.ARM64.Windows.listener,first]
    exact listener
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
    g.buffers,
    g.distinct,
    g.addressLayout,
    g.lengthLayout,
    by rw [length];exact cap,
    g.addressW,
    g.lengthR,
    g.lengthW,
    g.contextR,
    g.contextW,
    g.stack,
    g.separate⟩,identity⟩

end Libp2p.ShellAcceptPending.ARM64.Windows
