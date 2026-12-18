import Models.ShellBindX86_64LinuxService
import Proofs.ShellBindX86_64LinuxSocketArgs
import Proofs.ShellBindX86_64LinuxOptionArgs
import Proofs.ShellBindX86_64LinuxErrorArgs
import Proofs.ShellBindX86_64LinuxBridge
namespace Libp2p.ShellBind.X86_64.Linux
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)
open PeerEvict.X86_64 (Stable readStored)
set_option maxRecDepth 16000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
variable {r : Rights} {b : Word} {s t u v : Cpu} {m n : Mem}


variable {q : Request}

theorem openSocketReady (e : Boundary r b s q) (safe : Stable (owned s q) s.mem u.mem)
    (ip : u.rip = openSocketPC b) (live : u.ms = none) (stk : u.regs.rsp = frame s)
    (ret : u.rip+2 = openSocketRet b) :
    Native r 106 b (openSocketPC b) (openSocketRet b) u := by
  have permission := e.openSocketCode
  exact ⟨ip,live,by rw [stk];exact aligned e,by rw [ip];exact permission,ret,loaded e safe,rfl,rfl⟩


theorem v6Ready (e : Boundary r b s q) (safe : Stable (owned s q) s.mem u.mem)
    (ip : u.rip = v6PC b) (live : u.ms = none) (stk : u.regs.rsp = frame s)
    (ret : u.rip+2 = v6Ret b) :
    Native r 170 b (v6PC b) (v6Ret b) u := by
  have permission := e.v6Code
  exact ⟨ip,live,by rw [stk];exact aligned e,by rw [ip];exact permission,ret,loaded e safe,rfl,rfl⟩


theorem recvBufReady (e : Boundary r b s q) (safe : Stable (owned s q) s.mem u.mem)
    (ip : u.rip = recvBufPC b) (live : u.ms = none) (stk : u.regs.rsp = frame s)
    (ret : u.rip+2 = recvBufRet b) :
    Native r 216 b (recvBufPC b) (recvBufRet b) u := by
  have permission := e.recvBufCode
  exact ⟨ip,live,by rw [stk];exact aligned e,by rw [ip];exact permission,ret,loaded e safe,rfl,rfl⟩


theorem sendBufReady (e : Boundary r b s q) (safe : Stable (owned s q) s.mem u.mem)
    (ip : u.rip = sendBufPC b) (live : u.ms = none) (stk : u.regs.rsp = frame s)
    (ret : u.rip+2 = sendBufRet b) :
    Native r 262 b (sendBufPC b) (sendBufRet b) u := by
  have permission := e.sendBufCode
  exact ⟨ip,live,by rw [stk];exact aligned e,by rw [ip];exact permission,ret,loaded e safe,rfl,rfl⟩


theorem bindSocketReady (e : Boundary r b s q) (safe : Stable (owned s q) s.mem u.mem)
    (ip : u.rip = bindSocketPC b) (live : u.ms = none) (stk : u.regs.rsp = frame s)
    (ret : u.rip+2 = bindSocketRet b) :
    Native r 306 b (bindSocketPC b) (bindSocketRet b) u := by
  have permission := e.bindSocketCode
  exact ⟨ip,live,by rw [stk];exact aligned e,by rw [ip];exact permission,ret,loaded e safe,rfl,rfl⟩


theorem localNameReady (e : Boundary r b s q) (safe : Stable (owned s q) s.mem u.mem)
    (ip : u.rip = localNamePC b) (live : u.ms = none) (stk : u.regs.rsp = frame s)
    (ret : u.rip+2 = localNameRet b) :
    Native r 346 b (localNamePC b) (localNameRet b) u := by
  have permission := e.localNameCode
  exact ⟨ip,live,by rw [stk];exact aligned e,by rw [ip];exact permission,ret,loaded e safe,rfl,rfl⟩


theorem closeSocketReady (e : Boundary r b s q) (safe : Stable (owned s q) s.mem u.mem)
    (ip : u.rip = closeSocketPC b) (live : u.ms = none) (stk : u.regs.rsp = frame s)
    (ret : u.rip+2 = closeSocketRet b) :
    Native r 422 b (closeSocketPC b) (closeSocketRet b) u := by
  have permission := e.closeSocketCode
  exact ⟨ip,live,by rw [stk];exact aligned e,by rw [ip];exact permission,ret,loaded e safe,rfl,rfl⟩


theorem linkRead (s : Cpu) (m : Mem) (back : Word) (j : Nat) (hj : j+8 ≤ 296) :
    (store m (link s) back).readSize .q (frame s+word j) =
      m.readSize .q (frame s+word j) := by
  have addr : frame s+word j = link s+word (8+j) := by
    simp [link,word,BitVec.ofNat_add,← BitVec.add_assoc,BitVec.sub_add_cancel]
  rw [addr]
  simpa only [store,show word 0 = 0#64 by rfl, BitVec.add_zero] using skipWord (link s) (8+j) 0 (by omega) (by decide) (by omega) m back



theorem v6Words (b : Word) (s : Cpu) (q : Request) (m : Mem) :
    (v6Mem b s q m).readSize .q (frame s+200) = 1 := by
  simp [v6Mem,store,word,BitVec.add_assoc,readStored,v6Mem1] at ⊢

theorem recvBufWords (b : Word) (s : Cpu) (q : Request) (m : Mem) :
    (recvBufMem b s q m).readSize .q (frame s+200) = 4194304 := by
  simp [recvBufMem,store,word,BitVec.add_assoc,readStored,recvBufMem1] at ⊢

theorem sendBufWords (b : Word) (s : Cpu) (q : Request) (m : Mem) :
    (sendBufMem b s q m).readSize .q (frame s+200) = 4194304 := by
  simp [sendBufMem,store,word,BitVec.add_assoc,readStored,sendBufMem1] at ⊢

theorem localNameWords (b : Word) (s : Cpu) (q : Request) (m : Mem) :
    (localNameMem b s q m).readSize .q (frame s+176) = 128 := by
  simp [localNameMem,store,word,BitVec.add_assoc,readStored,localNameMem1] at ⊢

end Libp2p.ShellBind.X86_64.Linux
