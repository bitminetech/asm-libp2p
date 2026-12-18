import Proofs.ShellAcceptPendingX86_64WindowsArea
namespace Libp2p.ShellAcceptPending.X86_64.Windows
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)
open PeerEvict.X86_64 (Stable readStored)
set_option maxRecDepth 16000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
variable {r : Rights} {b : Word} {s t u v : Cpu} {m n : Mem}


variable {q : Request}

theorem nativeReady (e : Boundary r b s q) (_safe : Stable (owned s q) s.mem u.mem)
    (ip : u.rip = api b) (live : u.ms = none) (stk : u.regs.rsp = link s)
    (ret : ret u = resume b) :
    Native r b (api b) (resume b) u := by
  have permission := e.apiCode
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


theorem acceptWords (s : Cpu) (q : Request) (m : Mem) (back : Word) :
    (outgoing s (acceptMem s q m) back).readSize .q (desc s+128) = 128 ∧
    (outgoing s (acceptMem s q m) back).readSize .q (desc s+136) = q.listener := by
  have l176 := linkRead s (acceptMem s q m) back 176 (by decide)
  have l184 := linkRead s (acceptMem s q m) back 184 (by decide)
  simp [word] at l176 l184
  simp [outgoing,desc,BitVec.add_assoc]
  rw [l176,l184]
  have r176_184 := skipWord (frame s) 176 184 (by decide) (by decide) (by decide)
  simp [word] at r176_184
  simp [outgoing,acceptMem,store,word,desc,BitVec.add_assoc,readStored,acceptMem1,acceptMem2,r176_184]

theorem optionWords (s : Cpu) (q : Request) (m : Mem) (back : Word) :
    (outgoing s (optionMem s q m) back).readSize .q (frame s+200) = 1 ∧
    (outgoing s (optionMem s q m) back).readSize .q (frame s+32) = 4 := by
  have l200 := linkRead s (optionMem s q m) back 200 (by decide)
  have l32 := linkRead s (optionMem s q m) back 32 (by decide)
  simp [word] at l200 l32
  simp [outgoing,desc,BitVec.add_assoc]
  rw [l200,l32]
  have r200_32 := skipWord (frame s) 200 32 (by decide) (by decide) (by decide)
  simp [word] at r200_32
  simp [outgoing,optionMem,store,word,desc,BitVec.add_assoc,readStored,optionMem1,optionMem2,r200_32]

theorem openBoundary (service : ServiceMap r b s q)
    (safe : Stable (owned s q) s.mem u.mem) (args : ReadyArgs s q u)
    (stk : u.regs.rsp = link s) (ret : ret u = acceptRet b)
    (live : u.ms = none) (ip : u.rip = acceptPC b)
    (mem : u.mem = outgoing s (acceptMem s q m) (acceptRet b)) :
    ShellAcceptOne.X86_64.Windows.Boundary r (acceptPC b) u ∧ ShellAcceptOne.X86_64.Windows.listener u = q.listener := by
  have g := service.grant u safe args stk ret
  have vals := acceptWords s q m (acceptRet b)
  rw [← mem] at vals
  obtain ⟨cap,listener⟩ := vals
  have first : ShellAcceptOne.X86_64.Windows.context u = desc s+136 := args.1
  have length : ShellAcceptOne.X86_64.Windows.lengthPtr u = desc s+128 := args.2.2
  have identity : ShellAcceptOne.X86_64.Windows.listener u = q.listener := by
    rw [ShellAcceptOne.X86_64.Windows.listener,first]
    exact listener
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
    g.push,
    g.home,
    g.separate⟩,identity⟩

end Libp2p.ShellAcceptPending.X86_64.Windows
