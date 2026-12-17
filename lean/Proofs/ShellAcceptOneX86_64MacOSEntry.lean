import Proofs.ShellAcceptOneX86_64MacOSMemory
namespace Libp2p.ShellAcceptOne.X86_64.MacOS
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)
open PeerEvict.X86_64 (Stable readStored)
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
variable {r : Rights} {τ : Word} {b : Word} {s t u v : Cpu} {m n : Mem} {fd : Word} {err : Code} {snapshot : Mem}

structure AtSetup (snapshot : Mem) (τ : Word) (b : Word) (s : Cpu) (u : Cpu) (fd : Word) : Prop where
  pc : u.rip = SetupPC b
  live : u.ms = none
  keep : Kept s u
  stack : u.regs.rsp = outerLink s
  stored : Stored snapshot τ s u.mem fd
  arg : u.regs.rdi = context s
  resume : ret u = SetupRet b
  out : u.regs.rsi = context s+40

theorem AtSetup.area (h : AtSetup snapshot τ b s u fd) (p : Word) (h₁ : ShellPrepare.X86_64.owned u p) : work τ s p := by
  have z : Setup.owned s p := by
    simp only [ShellPrepare.X86_64.frame,ShellPrepare.X86_64.requestPtr,ShellPrepare.X86_64.output,ShellPrepare.X86_64.body,ShellPrepare.X86_64.scratch,ShellPrepare.X86_64.privateBytes,ShellPrepare.X86_64.owned,ShellPrepare.X86_64.inputs,ShellPrepare.X86_64.link,ShellPrepare.X86_64.nested,ShellPrepare.X86_64.ret,h.stack,h.arg,h.out] at h₁
    exact h₁
  exact .inl z

theorem enterSetup (e : Boundary r τ b s) (h : AtSetup snapshot τ b s u fd) :
    ShellPrepare.X86_64.Boundary r (SetupPC b) u := by
  have st := h.stored.1.1
  have g := e.setup
  have retEq : ShellPrepare.X86_64.ret u = SetupRet b := h.resume
  have cmd : u.mem.readSize .q (context s+8) = 4 ∧ u.mem.readSize .q (context s+16) = 4 ∧
      u.mem.readSize .q (context s+24) = 2 ∧ u.mem.readSize .q (context s+32) = 1 := by
    rw [source e st (p:=context s+8) (by simp [options]),source e st (p:=context s+16) (by simp [options]),
        source e st (p:=context s+24) (by simp [options]),source e st (p:=context s+32) (by simp [options])]
    exact e.commands
  refine {
    codeImage := ?_
    entry := h.pc
    live := h.live
    code := g.code
    targets := g.targets
    codeExtent := g.codeExtent
    apiCode := g.apiCode
    apiTarget := g.apiTarget
    alignedStack := ?_
    stackExtent := ?_
    retSlot := ?_
    canonicalRet := ?_
    externalReturn := ?_
    retR := ?_
    placement := g.placement
    childCode := ?_
    childRights := g.childRights
    childApi := g.childApi
    childTargets := g.childTargets
    childApiTarget := g.childApiTarget
    outside := g.outside
    layout := ?_
    extent := ?_
    commands := ?_
    sources := ?_
    outFree := ?_
    stackFree := ?_
    args := ?_
    optionRead := ?_
    outR := ?_
    outW := ?_
    stack := ?_
    linkFree := ?_
    separate := ?_
    childFree := ?_ }
  · unfold ShellPrepare.X86_64.ImageLoaded
    rw [← g.codeImage]
    apply List.map_congr_left
    intro j hj
    apply congrArg UInt8.ofBitVec
    exact st _ fun hit => (e.setupFree _ hit).1 ⟨j,List.mem_range.mp hj,rfl⟩
  · simp only [ShellPrepare.X86_64.frame,ShellPrepare.X86_64.requestPtr,ShellPrepare.X86_64.output,ShellPrepare.X86_64.body,ShellPrepare.X86_64.scratch,ShellPrepare.X86_64.privateBytes,ShellPrepare.X86_64.owned,ShellPrepare.X86_64.inputs,ShellPrepare.X86_64.link,ShellPrepare.X86_64.nested,retEq,h.stack,h.arg,h.out]
    exact g.alignedStack
  · simp only [ShellPrepare.X86_64.frame,ShellPrepare.X86_64.requestPtr,ShellPrepare.X86_64.output,ShellPrepare.X86_64.body,ShellPrepare.X86_64.scratch,ShellPrepare.X86_64.privateBytes,ShellPrepare.X86_64.owned,ShellPrepare.X86_64.inputs,ShellPrepare.X86_64.link,ShellPrepare.X86_64.nested,retEq,h.stack,h.arg,h.out]
    exact g.stackExtent
  · simp only [ShellPrepare.X86_64.frame,ShellPrepare.X86_64.requestPtr,ShellPrepare.X86_64.output,ShellPrepare.X86_64.body,ShellPrepare.X86_64.scratch,ShellPrepare.X86_64.privateBytes,ShellPrepare.X86_64.owned,ShellPrepare.X86_64.inputs,ShellPrepare.X86_64.link,ShellPrepare.X86_64.nested,retEq,h.stack,h.arg,h.out]
    exact g.retSlot
  · simp only [ShellPrepare.X86_64.frame,ShellPrepare.X86_64.requestPtr,ShellPrepare.X86_64.output,ShellPrepare.X86_64.body,ShellPrepare.X86_64.scratch,ShellPrepare.X86_64.privateBytes,ShellPrepare.X86_64.owned,ShellPrepare.X86_64.inputs,ShellPrepare.X86_64.link,ShellPrepare.X86_64.nested,retEq,h.stack,h.arg,h.out]
    exact g.canonicalRet
  · simp only [ShellPrepare.X86_64.frame,ShellPrepare.X86_64.requestPtr,ShellPrepare.X86_64.output,ShellPrepare.X86_64.body,ShellPrepare.X86_64.scratch,ShellPrepare.X86_64.privateBytes,ShellPrepare.X86_64.owned,ShellPrepare.X86_64.inputs,ShellPrepare.X86_64.link,ShellPrepare.X86_64.nested,retEq,h.stack,h.arg,h.out]
    exact g.externalReturn
  · simp only [ShellPrepare.X86_64.frame,ShellPrepare.X86_64.requestPtr,ShellPrepare.X86_64.output,ShellPrepare.X86_64.body,ShellPrepare.X86_64.scratch,ShellPrepare.X86_64.privateBytes,ShellPrepare.X86_64.owned,ShellPrepare.X86_64.inputs,ShellPrepare.X86_64.link,ShellPrepare.X86_64.nested,retEq,h.stack,h.arg,h.out]
    exact g.retR
  · unfold ShellFcntl.X86_64.ImageLoaded
    rw [← g.childCode]
    apply List.map_congr_left
    intro j hj
    apply congrArg UInt8.ofBitVec
    exact st _ fun hit => (e.childFree _ hit).1 ⟨j,List.mem_range.mp hj,rfl⟩
  · simp only [ShellPrepare.X86_64.frame,ShellPrepare.X86_64.requestPtr,ShellPrepare.X86_64.output,ShellPrepare.X86_64.body,ShellPrepare.X86_64.scratch,ShellPrepare.X86_64.privateBytes,ShellPrepare.X86_64.owned,ShellPrepare.X86_64.inputs,ShellPrepare.X86_64.link,ShellPrepare.X86_64.nested,retEq,h.stack,h.arg,h.out]
    exact g.layout
  · simp only [ShellPrepare.X86_64.frame,ShellPrepare.X86_64.requestPtr,ShellPrepare.X86_64.output,ShellPrepare.X86_64.body,ShellPrepare.X86_64.scratch,ShellPrepare.X86_64.privateBytes,ShellPrepare.X86_64.owned,ShellPrepare.X86_64.inputs,ShellPrepare.X86_64.link,ShellPrepare.X86_64.nested,retEq,h.stack,h.arg,h.out]
    exact g.extent
  · simp only [ShellPrepare.X86_64.frame,ShellPrepare.X86_64.requestPtr,ShellPrepare.X86_64.output,ShellPrepare.X86_64.body,ShellPrepare.X86_64.scratch,ShellPrepare.X86_64.privateBytes,ShellPrepare.X86_64.owned,ShellPrepare.X86_64.inputs,ShellPrepare.X86_64.link,ShellPrepare.X86_64.nested,retEq,h.stack,h.arg,h.out]
    exact cmd
  · simp only [ShellPrepare.X86_64.frame,ShellPrepare.X86_64.requestPtr,ShellPrepare.X86_64.output,ShellPrepare.X86_64.body,ShellPrepare.X86_64.scratch,ShellPrepare.X86_64.privateBytes,ShellPrepare.X86_64.owned,ShellPrepare.X86_64.inputs,ShellPrepare.X86_64.link,ShellPrepare.X86_64.nested,retEq,h.stack,h.arg,h.out]
    exact g.sources
  · simp only [ShellPrepare.X86_64.frame,ShellPrepare.X86_64.requestPtr,ShellPrepare.X86_64.output,ShellPrepare.X86_64.body,ShellPrepare.X86_64.scratch,ShellPrepare.X86_64.privateBytes,ShellPrepare.X86_64.owned,ShellPrepare.X86_64.inputs,ShellPrepare.X86_64.link,ShellPrepare.X86_64.nested,retEq,h.stack,h.arg,h.out]
    exact g.outFree
  · simp only [ShellPrepare.X86_64.frame,ShellPrepare.X86_64.requestPtr,ShellPrepare.X86_64.output,ShellPrepare.X86_64.body,ShellPrepare.X86_64.scratch,ShellPrepare.X86_64.privateBytes,ShellPrepare.X86_64.owned,ShellPrepare.X86_64.inputs,ShellPrepare.X86_64.link,ShellPrepare.X86_64.nested,retEq,h.stack,h.arg,h.out]
    exact g.stackFree
  · simp only [ShellPrepare.X86_64.frame,ShellPrepare.X86_64.requestPtr,ShellPrepare.X86_64.output,ShellPrepare.X86_64.body,ShellPrepare.X86_64.scratch,ShellPrepare.X86_64.privateBytes,ShellPrepare.X86_64.owned,ShellPrepare.X86_64.inputs,ShellPrepare.X86_64.link,ShellPrepare.X86_64.nested,retEq,h.stack,h.arg,h.out]
    exact g.args
  · simp only [ShellPrepare.X86_64.frame,ShellPrepare.X86_64.requestPtr,ShellPrepare.X86_64.output,ShellPrepare.X86_64.body,ShellPrepare.X86_64.scratch,ShellPrepare.X86_64.privateBytes,ShellPrepare.X86_64.owned,ShellPrepare.X86_64.inputs,ShellPrepare.X86_64.link,ShellPrepare.X86_64.nested,retEq,h.stack,h.arg,h.out]
    exact g.optionRead
  · simp only [ShellPrepare.X86_64.frame,ShellPrepare.X86_64.requestPtr,ShellPrepare.X86_64.output,ShellPrepare.X86_64.body,ShellPrepare.X86_64.scratch,ShellPrepare.X86_64.privateBytes,ShellPrepare.X86_64.owned,ShellPrepare.X86_64.inputs,ShellPrepare.X86_64.link,ShellPrepare.X86_64.nested,retEq,h.stack,h.arg,h.out]
    exact g.outR
  · simp only [ShellPrepare.X86_64.frame,ShellPrepare.X86_64.requestPtr,ShellPrepare.X86_64.output,ShellPrepare.X86_64.body,ShellPrepare.X86_64.scratch,ShellPrepare.X86_64.privateBytes,ShellPrepare.X86_64.owned,ShellPrepare.X86_64.inputs,ShellPrepare.X86_64.link,ShellPrepare.X86_64.nested,retEq,h.stack,h.arg,h.out]
    exact g.outW
  · simp only [ShellPrepare.X86_64.frame,ShellPrepare.X86_64.requestPtr,ShellPrepare.X86_64.output,ShellPrepare.X86_64.body,ShellPrepare.X86_64.scratch,ShellPrepare.X86_64.privateBytes,ShellPrepare.X86_64.owned,ShellPrepare.X86_64.inputs,ShellPrepare.X86_64.link,ShellPrepare.X86_64.nested,retEq,h.stack,h.arg,h.out]
    exact g.stack
  · simp only [ShellPrepare.X86_64.frame,ShellPrepare.X86_64.requestPtr,ShellPrepare.X86_64.output,ShellPrepare.X86_64.body,ShellPrepare.X86_64.scratch,ShellPrepare.X86_64.privateBytes,ShellPrepare.X86_64.owned,ShellPrepare.X86_64.inputs,ShellPrepare.X86_64.link,ShellPrepare.X86_64.nested,retEq,h.stack,h.arg,h.out]
    exact g.linkFree
  · simp only [ShellPrepare.X86_64.frame,ShellPrepare.X86_64.requestPtr,ShellPrepare.X86_64.output,ShellPrepare.X86_64.body,ShellPrepare.X86_64.scratch,ShellPrepare.X86_64.privateBytes,ShellPrepare.X86_64.owned,ShellPrepare.X86_64.inputs,ShellPrepare.X86_64.link,ShellPrepare.X86_64.nested,retEq,h.stack,h.arg,h.out]
    exact g.separate
  · simp only [ShellPrepare.X86_64.frame,ShellPrepare.X86_64.requestPtr,ShellPrepare.X86_64.output,ShellPrepare.X86_64.body,ShellPrepare.X86_64.scratch,ShellPrepare.X86_64.privateBytes,ShellPrepare.X86_64.owned,ShellPrepare.X86_64.inputs,ShellPrepare.X86_64.link,ShellPrepare.X86_64.nested,retEq,h.stack,h.arg,h.out]
    exact g.childFree

end Libp2p.ShellAcceptOne.X86_64.MacOS
