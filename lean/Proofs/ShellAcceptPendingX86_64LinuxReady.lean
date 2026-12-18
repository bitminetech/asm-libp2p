import Proofs.ShellAcceptPendingX86_64LinuxArea
namespace Libp2p.ShellAcceptPending.X86_64.Linux
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)
open PeerEvict.X86_64 (Stable readStored)
set_option maxRecDepth 16000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
variable {r : Rights} {b : Word} {s t u v : Cpu} {m n : Mem}


variable {q : Request}

theorem nativeReady (e : Boundary r b s q) (safe : Stable (owned s q) s.mem u.mem)
    (ip : u.rip = api b) (live : u.ms = none) (stk : u.regs.rsp = frame s)
    (ret : u.rip+2 = resume b) :
    Native r b (api b) (resume b) u := by
  have permission := e.apiCode
  exact ⟨ip,live,by rw [stk];exact aligned e,by rw [ip];exact permission,ret,loaded e safe,rfl,rfl⟩


theorem acceptReady (e : Boundary r b s q) (safe : Stable (owned s q) s.mem u.mem)
    (ip : u.rip = acceptPC b) (live : u.ms = none) (stk : u.regs.rsp = frame s)
    (ret : u.rip+2 = acceptRet b) :
    AcceptNative r b (acceptPC b) (acceptRet b) u := by
  have permission := e.openCode
  exact ⟨ip,live,by rw [stk];exact aligned e,by rw [ip];exact permission,ret,loaded e safe,rfl,rfl⟩


theorem linkRead (s : Cpu) (m : Mem) (back : Word) (j : Nat) (hj : j+8 ≤ 296) :
    (store m (link s) back).readSize .q (frame s+word j) =
      m.readSize .q (frame s+word j) := by
  have addr : frame s+word j = link s+word (8+j) := by
    simp [link,word,BitVec.ofNat_add,← BitVec.add_assoc,BitVec.sub_add_cancel]
  rw [addr]
  simpa only [store,show word 0 = 0#64 by rfl, BitVec.add_zero] using skipWord (link s) (8+j) 0 (by omega) (by decide) (by omega) m back


theorem acceptWords (s : Cpu) (q : Request) (m : Mem) (back : Word) :
    (outgoing s (acceptMem s q m) back).readSize .q (desc s+128) = 128 := by
  simp [outgoing,acceptMem,store,word,desc,BitVec.add_assoc,readStored,acceptMem1]

theorem optionWords (s : Cpu) (q : Request) (m : Mem) (back : Word) :
    (outgoing s (optionMem s q m) back).readSize .q (frame s+200) = 1 := by
  simp [outgoing,optionMem,store,word,desc,BitVec.add_assoc,readStored,optionMem1]

end Libp2p.ShellAcceptPending.X86_64.Linux
