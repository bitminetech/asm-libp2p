import Models.ShellBindX86_64MacOSService
import Proofs.ShellBindX86_64MacOSSocketArgs
import Proofs.ShellBindX86_64MacOSOptionArgs
import Proofs.ShellBindX86_64MacOSErrorArgs
import Proofs.ShellBindX86_64MacOSBridge
namespace Libp2p.ShellBind.X86_64.MacOS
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
    by rw [stk];exact e.linkR,by rw [stk,pos];omega⟩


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
    by rw [stk];exact e.linkR,by rw [stk,pos];omega⟩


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
    by rw [stk];exact e.linkR,by rw [stk,pos];omega⟩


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
    by rw [stk];exact e.linkR,by rw [stk,pos];omega⟩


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
    by rw [stk];exact e.linkR,by rw [stk,pos];omega⟩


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
    by rw [stk];exact e.linkR,by rw [stk,pos];omega⟩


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
    by rw [stk];exact e.linkR,by rw [stk,pos];omega⟩


theorem linkRead (s : Cpu) (m : Mem) (back : Word) (j : Nat) (hj : j+8 ≤ 296) :
    (store m (link s) back).readSize .q (frame s+word j) =
      m.readSize .q (frame s+word j) := by
  have addr : frame s+word j = link s+word (8+j) := by
    simp [link,word,BitVec.ofNat_add,← BitVec.add_assoc,BitVec.sub_add_cancel]
  rw [addr]
  simpa only [store,show word 0 = 0#64 by rfl, BitVec.add_zero] using skipWord (link s) (8+j) 0 (by omega) (by decide) (by omega) m back



theorem openSocketWords (b : Word) (s : Cpu) (q : Request) (m : Mem) :
    (openSocketMem b s q m).readSize .q (frame s+48) = family .macos q ∧
    (openSocketMem b s q m).readSize .q (frame s+56) = 4 ∧
    (openSocketMem b s q m).readSize .q (frame s+64) = 4 ∧
    (openSocketMem b s q m).readSize .q (frame s+72) = 2 ∧
    (openSocketMem b s q m).readSize .q (frame s+80) = 1 := by
  have l48 := linkRead s (openSocketMem5 s q m) (openSocketRet b) 48 (by decide)
  have l56 := linkRead s (openSocketMem5 s q m) (openSocketRet b) 56 (by decide)
  have l64 := linkRead s (openSocketMem5 s q m) (openSocketRet b) 64 (by decide)
  have l72 := linkRead s (openSocketMem5 s q m) (openSocketRet b) 72 (by decide)
  have l80 := linkRead s (openSocketMem5 s q m) (openSocketRet b) 80 (by decide)
  simp [word] at l48 l56 l64 l72 l80
  have r48_56 := skipWord (frame s) 48 56 (by decide) (by decide) (by decide)
  have r48_64 := skipWord (frame s) 48 64 (by decide) (by decide) (by decide)
  have r48_72 := skipWord (frame s) 48 72 (by decide) (by decide) (by decide)
  have r48_80 := skipWord (frame s) 48 80 (by decide) (by decide) (by decide)
  have r56_64 := skipWord (frame s) 56 64 (by decide) (by decide) (by decide)
  have r56_72 := skipWord (frame s) 56 72 (by decide) (by decide) (by decide)
  have r56_80 := skipWord (frame s) 56 80 (by decide) (by decide) (by decide)
  have r64_72 := skipWord (frame s) 64 72 (by decide) (by decide) (by decide)
  have r64_80 := skipWord (frame s) 64 80 (by decide) (by decide) (by decide)
  have r72_80 := skipWord (frame s) 72 80 (by decide) (by decide) (by decide)
  simp [word] at r48_56 r48_64 r48_72 r48_80 r56_64 r56_72 r56_80 r64_72 r64_80 r72_80
  simp [openSocketMem,store,word,BitVec.add_assoc,readStored,openSocketMem1,openSocketMem2,openSocketMem3,openSocketMem4,openSocketMem5,l48,l56,l64,l72,l80,r48_56,r48_64,r48_72,r48_80,r56_64,r56_72,r56_80,r64_72,r64_80,r72_80] at l48 l56 l64 l72 l80 ⊢
  all_goals exact ⟨l48,l56,l64,l72,l80⟩

theorem v6Words (b : Word) (s : Cpu) (q : Request) (m : Mem) :
    (v6Mem b s q m).readSize .q (frame s+200) = 1 := by
  have l200 := linkRead s (v6Mem1 s q m) (v6Ret b) 200 (by decide)
  simp [word] at l200
  simp [v6Mem,store,word,BitVec.add_assoc,readStored,v6Mem1,l200] at l200 ⊢
  all_goals exact l200

theorem recvBufWords (b : Word) (s : Cpu) (q : Request) (m : Mem) :
    (recvBufMem b s q m).readSize .q (frame s+200) = 4194304 := by
  have l200 := linkRead s (recvBufMem1 s q m) (recvBufRet b) 200 (by decide)
  simp [word] at l200
  simp [recvBufMem,store,word,BitVec.add_assoc,readStored,recvBufMem1,l200] at l200 ⊢
  all_goals exact l200

theorem sendBufWords (b : Word) (s : Cpu) (q : Request) (m : Mem) :
    (sendBufMem b s q m).readSize .q (frame s+200) = 4194304 := by
  have l200 := linkRead s (sendBufMem1 s q m) (sendBufRet b) 200 (by decide)
  simp [word] at l200
  simp [sendBufMem,store,word,BitVec.add_assoc,readStored,sendBufMem1,l200] at l200 ⊢
  all_goals exact l200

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
    ShellUdpSocket.X86_64.MacOS.Boundary r q.errnoCell (openSocketPC b) u ∧ ShellUdpSocket.X86_64.MacOS.family u = family .macos q := by
  have g := service.grant u safe args stk ret
  have vals := openSocketWords b s q m
  rw [← mem] at vals
  obtain ⟨dom,commands⟩ := vals
  have first : ShellUdpSocket.X86_64.MacOS.context u = frame s+48 := args
  have identity : ShellUdpSocket.X86_64.MacOS.family u = family .macos q := by
    rw [ShellUdpSocket.X86_64.MacOS.family,first]
    exact dom

  have flags : u.mem.readSize .q (ShellUdpSocket.X86_64.MacOS.context u+8) = 4 ∧
      u.mem.readSize .q (ShellUdpSocket.X86_64.MacOS.context u+16) = 4 ∧
      u.mem.readSize .q (ShellUdpSocket.X86_64.MacOS.context u+24) = 2 ∧
      u.mem.readSize .q (ShellUdpSocket.X86_64.MacOS.context u+32) = 1 := by
    simpa [first,BitVec.add_assoc] using commands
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
    g.push,
    g.separate⟩,identity⟩

end Libp2p.ShellBind.X86_64.MacOS
