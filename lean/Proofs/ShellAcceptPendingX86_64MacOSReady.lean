import Proofs.ShellAcceptPendingX86_64MacOSArea
namespace Libp2p.ShellAcceptPending.X86_64.MacOS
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
    by rw [stk];exact e.linkR,by rw [stk,pos];omega⟩


theorem linkRead (s : Cpu) (m : Mem) (back : Word) (j : Nat) (hj : j+8 ≤ 296) :
    (store m (link s) back).readSize .q (frame s+word j) =
      m.readSize .q (frame s+word j) := by
  have addr : frame s+word j = link s+word (8+j) := by
    simp [link,word,BitVec.ofNat_add,← BitVec.add_assoc,BitVec.sub_add_cancel]
  rw [addr]
  simpa only [store,show word 0 = 0#64 by rfl, BitVec.add_zero] using skipWord (link s) (8+j) 0 (by omega) (by decide) (by omega) m back


theorem acceptWords (s : Cpu) (q : Request) (m : Mem) (back : Word) :
    (outgoing s (acceptMem s q m) back).readSize .q (desc s+128) = 128 ∧
    (outgoing s (acceptMem s q m) back).readSize .q (desc s+136) = q.listener ∧
    (outgoing s (acceptMem s q m) back).readSize .q (desc s+144) = 4 ∧
    (outgoing s (acceptMem s q m) back).readSize .q (desc s+152) = 4 ∧
    (outgoing s (acceptMem s q m) back).readSize .q (desc s+160) = 2 ∧
    (outgoing s (acceptMem s q m) back).readSize .q (desc s+168) = 1 := by
  have l176 := linkRead s (acceptMem s q m) back 176 (by decide)
  have l184 := linkRead s (acceptMem s q m) back 184 (by decide)
  have l192 := linkRead s (acceptMem s q m) back 192 (by decide)
  have l200 := linkRead s (acceptMem s q m) back 200 (by decide)
  have l208 := linkRead s (acceptMem s q m) back 208 (by decide)
  have l216 := linkRead s (acceptMem s q m) back 216 (by decide)
  simp [word] at l176 l184 l192 l200 l208 l216
  simp [outgoing,desc,BitVec.add_assoc]
  rw [l176,l184,l192,l200,l208,l216]
  have r176_184 := skipWord (frame s) 176 184 (by decide) (by decide) (by decide)
  have r176_192 := skipWord (frame s) 176 192 (by decide) (by decide) (by decide)
  have r176_200 := skipWord (frame s) 176 200 (by decide) (by decide) (by decide)
  have r176_208 := skipWord (frame s) 176 208 (by decide) (by decide) (by decide)
  have r176_216 := skipWord (frame s) 176 216 (by decide) (by decide) (by decide)
  have r184_192 := skipWord (frame s) 184 192 (by decide) (by decide) (by decide)
  have r184_200 := skipWord (frame s) 184 200 (by decide) (by decide) (by decide)
  have r184_208 := skipWord (frame s) 184 208 (by decide) (by decide) (by decide)
  have r184_216 := skipWord (frame s) 184 216 (by decide) (by decide) (by decide)
  have r192_200 := skipWord (frame s) 192 200 (by decide) (by decide) (by decide)
  have r192_208 := skipWord (frame s) 192 208 (by decide) (by decide) (by decide)
  have r192_216 := skipWord (frame s) 192 216 (by decide) (by decide) (by decide)
  have r200_208 := skipWord (frame s) 200 208 (by decide) (by decide) (by decide)
  have r200_216 := skipWord (frame s) 200 216 (by decide) (by decide) (by decide)
  have r208_216 := skipWord (frame s) 208 216 (by decide) (by decide) (by decide)
  simp [word] at r176_184 r176_192 r176_200 r176_208 r176_216 r184_192 r184_200 r184_208 r184_216 r192_200 r192_208 r192_216 r200_208 r200_216 r208_216
  simp [outgoing,acceptMem,store,word,desc,BitVec.add_assoc,readStored,acceptMem1,acceptMem2,acceptMem3,acceptMem4,acceptMem5,acceptMem6,r176_184,r176_192,r176_200,r176_208,r176_216,r184_192,r184_200,r184_208,r184_216,r192_200,r192_208,r192_216,r200_208,r200_216,r208_216]

theorem optionWords (s : Cpu) (q : Request) (m : Mem) (back : Word) :
    (outgoing s (optionMem s q m) back).readSize .q (frame s+200) = 1 := by
  have l200 := linkRead s (optionMem s q m) back 200 (by decide)
  simp [word] at l200
  simp [outgoing,desc,BitVec.add_assoc]
  rw [l200]
  simp [outgoing,optionMem,store,word,desc,BitVec.add_assoc,readStored,optionMem1]

theorem openBoundary (service : ServiceMap r b s q)
    (safe : Stable (owned s q) s.mem u.mem) (args : ReadyArgs s q u)
    (stk : u.regs.rsp = link s) (ret : ret u = acceptRet b)
    (live : u.ms = none) (ip : u.rip = acceptPC b)
    (mem : u.mem = outgoing s (acceptMem s q m) (acceptRet b)) :
    ShellAcceptOne.X86_64.MacOS.Boundary r q.errnoCell (acceptPC b) u ∧ ShellAcceptOne.X86_64.MacOS.listener u = q.listener := by
  have g := service.grant u safe args stk ret
  have vals := acceptWords s q m (acceptRet b)
  rw [← mem] at vals
  obtain ⟨cap,listener,commands⟩ := vals
  have first : ShellAcceptOne.X86_64.MacOS.context u = desc s+136 := args.1
  have length : ShellAcceptOne.X86_64.MacOS.lengthPtr u = desc s+128 := args.2.2
  have identity : ShellAcceptOne.X86_64.MacOS.listener u = q.listener := by
    rw [ShellAcceptOne.X86_64.MacOS.listener,first]
    exact listener

  have flags : u.mem.readSize .q (ShellAcceptOne.X86_64.MacOS.context u+8) = 4 ∧
      u.mem.readSize .q (ShellAcceptOne.X86_64.MacOS.context u+16) = 4 ∧
      u.mem.readSize .q (ShellAcceptOne.X86_64.MacOS.context u+24) = 2 ∧
      u.mem.readSize .q (ShellAcceptOne.X86_64.MacOS.context u+32) = 1 := by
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
    g.buffers,
    g.distinct,
    g.addressLayout,
    g.lengthLayout,
    by rw [length];exact cap,
    g.addressW,
    g.lengthR,
    g.lengthW,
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

end Libp2p.ShellAcceptPending.X86_64.MacOS
