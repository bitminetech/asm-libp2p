import Models.ShellBindX86_64WindowsService
import Proofs.ShellBindX86_64WindowsSocketArgs
import Proofs.ShellBindX86_64WindowsOptionArgs
import Proofs.ShellBindX86_64WindowsErrorArgs
import Proofs.ShellBindX86_64WindowsBridge
namespace Libp2p.ShellBind.X86_64.Windows
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)
open PeerEvict.X86_64 (Stable readStored)
set_option maxRecDepth 16000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
variable {r : Rights} {b : Word} {s t u v : Cpu} {m n : Mem}


variable {q : Request}

theorem v6Ready (e : Boundary r b s q) (_safe : Stable (owned s q) s.mem u.mem)
    (ip : u.rip = v6PC b) (live : u.ms = none) (stk : u.regs.rsp = link s)
    (ret : ret u = v6Ret b) :
    Native r b (v6PC b) (v6Ret b) u := by
  have permission := e.v6Code
  have lo := e.stackExtent
  have al := e.stackAlignment
  have hi := e.retSlot
  have pos : (link s).toNat = s.regs.rsp.toNat - 304 := by
    have step : link s = s.regs.rsp - 304 := by simp [link,frame,BitVec.sub_eq_add_neg,BitVec.add_assoc]
    rw [step,BitVec.toNat_sub_of_le (by rw [BitVec.le_def];change 304 ≤ _; omega)]
    rfl
  refine ⟨ip,live,by rw [stk,pos];omega,by rw [ip];exact permission,ret,
    by rw [stk];exact e.linkR,by rw [stk,pos];omega,?_⟩
  rw [stk,show link s+8 = frame s by simp [link,BitVec.sub_add_cancel]]
  exact e.home


theorem recvBufReady (e : Boundary r b s q) (_safe : Stable (owned s q) s.mem u.mem)
    (ip : u.rip = recvBufPC b) (live : u.ms = none) (stk : u.regs.rsp = link s)
    (ret : ret u = recvBufRet b) :
    Native r b (recvBufPC b) (recvBufRet b) u := by
  have permission := e.recvBufCode
  have lo := e.stackExtent
  have al := e.stackAlignment
  have hi := e.retSlot
  have pos : (link s).toNat = s.regs.rsp.toNat - 304 := by
    have step : link s = s.regs.rsp - 304 := by simp [link,frame,BitVec.sub_eq_add_neg,BitVec.add_assoc]
    rw [step,BitVec.toNat_sub_of_le (by rw [BitVec.le_def];change 304 ≤ _; omega)]
    rfl
  refine ⟨ip,live,by rw [stk,pos];omega,by rw [ip];exact permission,ret,
    by rw [stk];exact e.linkR,by rw [stk,pos];omega,?_⟩
  rw [stk,show link s+8 = frame s by simp [link,BitVec.sub_add_cancel]]
  exact e.home


theorem sendBufReady (e : Boundary r b s q) (_safe : Stable (owned s q) s.mem u.mem)
    (ip : u.rip = sendBufPC b) (live : u.ms = none) (stk : u.regs.rsp = link s)
    (ret : ret u = sendBufRet b) :
    Native r b (sendBufPC b) (sendBufRet b) u := by
  have permission := e.sendBufCode
  have lo := e.stackExtent
  have al := e.stackAlignment
  have hi := e.retSlot
  have pos : (link s).toNat = s.regs.rsp.toNat - 304 := by
    have step : link s = s.regs.rsp - 304 := by simp [link,frame,BitVec.sub_eq_add_neg,BitVec.add_assoc]
    rw [step,BitVec.toNat_sub_of_le (by rw [BitVec.le_def];change 304 ≤ _; omega)]
    rfl
  refine ⟨ip,live,by rw [stk,pos];omega,by rw [ip];exact permission,ret,
    by rw [stk];exact e.linkR,by rw [stk,pos];omega,?_⟩
  rw [stk,show link s+8 = frame s by simp [link,BitVec.sub_add_cancel]]
  exact e.home


theorem bindSocketReady (e : Boundary r b s q) (_safe : Stable (owned s q) s.mem u.mem)
    (ip : u.rip = bindSocketPC b) (live : u.ms = none) (stk : u.regs.rsp = link s)
    (ret : ret u = bindSocketRet b) :
    Native r b (bindSocketPC b) (bindSocketRet b) u := by
  have permission := e.bindSocketCode
  have lo := e.stackExtent
  have al := e.stackAlignment
  have hi := e.retSlot
  have pos : (link s).toNat = s.regs.rsp.toNat - 304 := by
    have step : link s = s.regs.rsp - 304 := by simp [link,frame,BitVec.sub_eq_add_neg,BitVec.add_assoc]
    rw [step,BitVec.toNat_sub_of_le (by rw [BitVec.le_def];change 304 ≤ _; omega)]
    rfl
  refine ⟨ip,live,by rw [stk,pos];omega,by rw [ip];exact permission,ret,
    by rw [stk];exact e.linkR,by rw [stk,pos];omega,?_⟩
  rw [stk,show link s+8 = frame s by simp [link,BitVec.sub_add_cancel]]
  exact e.home


theorem localNameReady (e : Boundary r b s q) (_safe : Stable (owned s q) s.mem u.mem)
    (ip : u.rip = localNamePC b) (live : u.ms = none) (stk : u.regs.rsp = link s)
    (ret : ret u = localNameRet b) :
    Native r b (localNamePC b) (localNameRet b) u := by
  have permission := e.localNameCode
  have lo := e.stackExtent
  have al := e.stackAlignment
  have hi := e.retSlot
  have pos : (link s).toNat = s.regs.rsp.toNat - 304 := by
    have step : link s = s.regs.rsp - 304 := by simp [link,frame,BitVec.sub_eq_add_neg,BitVec.add_assoc]
    rw [step,BitVec.toNat_sub_of_le (by rw [BitVec.le_def];change 304 ≤ _; omega)]
    rfl
  refine ⟨ip,live,by rw [stk,pos];omega,by rw [ip];exact permission,ret,
    by rw [stk];exact e.linkR,by rw [stk,pos];omega,?_⟩
  rw [stk,show link s+8 = frame s by simp [link,BitVec.sub_add_cancel]]
  exact e.home


theorem lastErrorReady (e : Boundary r b s q) (_safe : Stable (owned s q) s.mem u.mem)
    (ip : u.rip = lastErrorPC b) (live : u.ms = none) (stk : u.regs.rsp = link s)
    (ret : ret u = lastErrorRet b) :
    Native r b (lastErrorPC b) (lastErrorRet b) u := by
  have permission := e.lastErrorCode
  have lo := e.stackExtent
  have al := e.stackAlignment
  have hi := e.retSlot
  have pos : (link s).toNat = s.regs.rsp.toNat - 304 := by
    have step : link s = s.regs.rsp - 304 := by simp [link,frame,BitVec.sub_eq_add_neg,BitVec.add_assoc]
    rw [step,BitVec.toNat_sub_of_le (by rw [BitVec.le_def];change 304 ≤ _; omega)]
    rfl
  refine ⟨ip,live,by rw [stk,pos];omega,by rw [ip];exact permission,ret,
    by rw [stk];exact e.linkR,by rw [stk,pos];omega,?_⟩
  rw [stk,show link s+8 = frame s by simp [link,BitVec.sub_add_cancel]]
  exact e.home


theorem closeSocketReady (e : Boundary r b s q) (_safe : Stable (owned s q) s.mem u.mem)
    (ip : u.rip = closeSocketPC b) (live : u.ms = none) (stk : u.regs.rsp = link s)
    (ret : ret u = closeSocketRet b) :
    Native r b (closeSocketPC b) (closeSocketRet b) u := by
  have permission := e.closeSocketCode
  have lo := e.stackExtent
  have al := e.stackAlignment
  have hi := e.retSlot
  have pos : (link s).toNat = s.regs.rsp.toNat - 304 := by
    have step : link s = s.regs.rsp - 304 := by simp [link,frame,BitVec.sub_eq_add_neg,BitVec.add_assoc]
    rw [step,BitVec.toNat_sub_of_le (by rw [BitVec.le_def];change 304 ≤ _; omega)]
    rfl
  refine ⟨ip,live,by rw [stk,pos];omega,by rw [ip];exact permission,ret,
    by rw [stk];exact e.linkR,by rw [stk,pos];omega,?_⟩
  rw [stk,show link s+8 = frame s by simp [link,BitVec.sub_add_cancel]]
  exact e.home


theorem linkRead (s : Cpu) (m : Mem) (back : Word) (j : Nat) (hj : j+8 ≤ 296) :
    (store m (link s) back).readSize .q (frame s+word j) =
      m.readSize .q (frame s+word j) := by
  have addr : frame s+word j = link s+word (8+j) := by
    simp [link,word,BitVec.ofNat_add,← BitVec.add_assoc,BitVec.sub_add_cancel]
  rw [addr]
  simpa only [store,show word 0 = 0#64 by rfl, BitVec.add_zero] using skipWord (link s) (8+j) 0 (by omega) (by decide) (by omega) m back



theorem openSocketWords (b : Word) (s : Cpu) (q : Request) (m : Mem) :
    (openSocketMem b s q m).readSize .q (frame s+0) = family .windows q := by
  have l0 := linkRead s (openSocketMem1 s q m) (openSocketRet b) 0 (by decide)
  simp [word] at l0
  simp [openSocketMem,store,word,BitVec.add_assoc,readStored,openSocketMem1,l0] at l0 ⊢
  all_goals exact l0

theorem v6Words (b : Word) (s : Cpu) (q : Request) (m : Mem) :
    (v6Mem b s q m).readSize .q (frame s+200) = 1 ∧
    (v6Mem b s q m).readSize .q (frame s+32) = 4 := by
  have l200 := linkRead s (v6Mem2 s q m) (v6Ret b) 200 (by decide)
  have l32 := linkRead s (v6Mem2 s q m) (v6Ret b) 32 (by decide)
  simp [word] at l200 l32
  have r200_32 := skipWord (frame s) 200 32 (by decide) (by decide) (by decide)
  simp [word] at r200_32
  simp [v6Mem,store,word,BitVec.add_assoc,readStored,v6Mem1,v6Mem2,l200,l32,r200_32] at l200 l32 ⊢
  all_goals exact ⟨l200,l32⟩

theorem recvBufWords (b : Word) (s : Cpu) (q : Request) (m : Mem) :
    (recvBufMem b s q m).readSize .q (frame s+200) = 4194304 ∧
    (recvBufMem b s q m).readSize .q (frame s+32) = 4 := by
  have l200 := linkRead s (recvBufMem2 s q m) (recvBufRet b) 200 (by decide)
  have l32 := linkRead s (recvBufMem2 s q m) (recvBufRet b) 32 (by decide)
  simp [word] at l200 l32
  have r200_32 := skipWord (frame s) 200 32 (by decide) (by decide) (by decide)
  simp [word] at r200_32
  simp [recvBufMem,store,word,BitVec.add_assoc,readStored,recvBufMem1,recvBufMem2,l200,l32,r200_32] at l200 l32 ⊢
  all_goals exact ⟨l200,l32⟩

theorem sendBufWords (b : Word) (s : Cpu) (q : Request) (m : Mem) :
    (sendBufMem b s q m).readSize .q (frame s+200) = 4194304 ∧
    (sendBufMem b s q m).readSize .q (frame s+32) = 4 := by
  have l200 := linkRead s (sendBufMem2 s q m) (sendBufRet b) 200 (by decide)
  have l32 := linkRead s (sendBufMem2 s q m) (sendBufRet b) 32 (by decide)
  simp [word] at l200 l32
  have r200_32 := skipWord (frame s) 200 32 (by decide) (by decide) (by decide)
  simp [word] at r200_32
  simp [sendBufMem,store,word,BitVec.add_assoc,readStored,sendBufMem1,sendBufMem2,l200,l32,r200_32] at l200 l32 ⊢
  all_goals exact ⟨l200,l32⟩

theorem localNameWords (b : Word) (s : Cpu) (q : Request) (m : Mem) :
    (localNameMem b s q m).readSize .q (frame s+176) = 128 := by
  have l176 := linkRead s (localNameMem1 s q m) (localNameRet b) 176 (by decide)
  simp [word] at l176
  simp [localNameMem,store,word,BitVec.add_assoc,readStored,localNameMem1,l176] at l176 ⊢
  all_goals exact l176

theorem openBoundary (service : ServiceMap r b s q)
    (safe : Stable (owned s q) s.mem u.mem) (args : ReadyArgs s u)
    (stk : u.regs.rsp = link s) (ret : ret u = openSocketRet b)
    (live : u.ms = none) (ip : u.rip = openSocketPC b)
    (mem : u.mem = openSocketMem b s q m) :
    ShellUdpSocket.X86_64.Windows.Boundary r (openSocketPC b) u ∧ ShellUdpSocket.X86_64.Windows.family u = family .windows q := by
  have g := service.grant u safe args stk ret
  have vals := openSocketWords b s q m
  rw [← mem] at vals
  have dom := vals
  have first : ShellUdpSocket.X86_64.Windows.context u = frame s+0 := args
  have identity : ShellUdpSocket.X86_64.Windows.family u = family .windows q := by
    rw [ShellUdpSocket.X86_64.Windows.family,first]
    exact dom
  exact ⟨⟨g.codeImage,
    ip,
    live,
    g.code,
    g.targets,
    g.codeExtent,
    g.alignedStack,
    g.stackExtent,
    g.retSlot,
    g.canonicalRet,
    g.externalReturn,
    g.retR,
    g.placement,
    g.openCode,
    g.openTarget,
    g.errorCode,
    g.errorTarget,
    g.closeCode,
    g.closeTarget,
    g.setup,
    g.setupFree,
    g.reset,
    g.resetFree,
    g.aligned,
    g.extent,
    g.independent,
    g.stackFree,
    g.contextR,
    g.contextW,
    g.stack,
    g.push,
    g.home,
    g.separate⟩,identity⟩

end Libp2p.ShellBind.X86_64.Windows
