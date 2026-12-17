import Proofs.ShellUdpSocketX86_64WindowsMemory
namespace Libp2p.ShellUdpSocket.X86_64.Windows
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)
open PeerEvict.X86_64 (Stable readStored)
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
variable {r : Rights} {b : Word} {s t u v : Cpu} {m n : Mem} {fd : Word} {err : Code}

structure AtSetup (b : Word) (s : Cpu) (u : Cpu) (fd : Word) : Prop where
  pc : u.rip = SetupPC b
  live : u.ms = none
  keep : Kept s u
  stack : u.regs.rsp = outerLink s
  stored : Stored s u.mem fd
  arg : u.regs.rdi = context s
  resume : ret u = SetupRet b

theorem AtSetup.area (h : AtSetup b s u fd) (p : Word) (h₁ : ShellNonblock.X86_64.privateBytes u p) : work s p := by
  have z : Setup.privateBytes s p := by
    simp only [ShellNonblock.X86_64.frame,ShellNonblock.X86_64.field,ShellNonblock.X86_64.privateBytes,ShellNonblock.X86_64.link,ShellNonblock.X86_64.arg,ShellNonblock.X86_64.ret,h.stack,h.arg] at h₁
    exact h₁
  exact .inl z

theorem enterSetup (e : Boundary r b s) (h : AtSetup b s u fd) :
    ShellNonblock.X86_64.Boundary r (SetupPC b) u := by
  have st := h.stored.1.1
  have g := e.setup
  have retEq : ShellNonblock.X86_64.ret u = SetupRet b := h.resume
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
    context := ?_
    aligned := ?_
    fieldR := ?_
    slot := ?_
    nativeStack := ?_
    separate := ?_
    independent := ?_ }
  · unfold ShellNonblock.X86_64.ImageLoaded
    rw [← g.codeImage]
    apply List.map_congr_left
    intro j hj
    apply congrArg UInt8.ofBitVec
    exact st _ fun hit => (e.setupFree _ hit).1 ⟨j,List.mem_range.mp hj,rfl⟩
  · simp only [ShellNonblock.X86_64.frame,ShellNonblock.X86_64.field,ShellNonblock.X86_64.privateBytes,ShellNonblock.X86_64.link,ShellNonblock.X86_64.arg,retEq,h.stack,h.arg]
    exact g.alignedStack
  · simp only [ShellNonblock.X86_64.frame,ShellNonblock.X86_64.field,ShellNonblock.X86_64.privateBytes,ShellNonblock.X86_64.link,ShellNonblock.X86_64.arg,retEq,h.stack,h.arg]
    exact g.stackExtent
  · simp only [ShellNonblock.X86_64.frame,ShellNonblock.X86_64.field,ShellNonblock.X86_64.privateBytes,ShellNonblock.X86_64.link,ShellNonblock.X86_64.arg,retEq,h.stack,h.arg]
    exact g.retSlot
  · simp only [ShellNonblock.X86_64.frame,ShellNonblock.X86_64.field,ShellNonblock.X86_64.privateBytes,ShellNonblock.X86_64.link,ShellNonblock.X86_64.arg,retEq,h.stack,h.arg]
    exact g.canonicalRet
  · simp only [ShellNonblock.X86_64.frame,ShellNonblock.X86_64.field,ShellNonblock.X86_64.privateBytes,ShellNonblock.X86_64.link,ShellNonblock.X86_64.arg,retEq,h.stack,h.arg]
    exact g.externalReturn
  · simp only [ShellNonblock.X86_64.frame,ShellNonblock.X86_64.field,ShellNonblock.X86_64.privateBytes,ShellNonblock.X86_64.link,ShellNonblock.X86_64.arg,retEq,h.stack,h.arg]
    exact g.retR
  · simp only [ShellNonblock.X86_64.frame,ShellNonblock.X86_64.field,ShellNonblock.X86_64.privateBytes,ShellNonblock.X86_64.link,ShellNonblock.X86_64.arg,retEq,h.stack,h.arg]
    exact g.bounds
  · simp only [ShellNonblock.X86_64.frame,ShellNonblock.X86_64.field,ShellNonblock.X86_64.privateBytes,ShellNonblock.X86_64.link,ShellNonblock.X86_64.arg,retEq,h.stack,h.arg]
    exact g.aligned
  · simp only [ShellNonblock.X86_64.frame,ShellNonblock.X86_64.field,ShellNonblock.X86_64.privateBytes,ShellNonblock.X86_64.link,ShellNonblock.X86_64.arg,retEq,h.stack,h.arg]
    exact g.fieldR
  · simp only [ShellNonblock.X86_64.frame,ShellNonblock.X86_64.field,ShellNonblock.X86_64.privateBytes,ShellNonblock.X86_64.link,ShellNonblock.X86_64.arg,retEq,h.stack,h.arg]
    exact g.slot
  · simp only [ShellNonblock.X86_64.frame,ShellNonblock.X86_64.field,ShellNonblock.X86_64.privateBytes,ShellNonblock.X86_64.link,ShellNonblock.X86_64.arg,retEq,h.stack,h.arg]
    exact g.nativeStack
  · simp only [ShellNonblock.X86_64.frame,ShellNonblock.X86_64.field,ShellNonblock.X86_64.privateBytes,ShellNonblock.X86_64.link,ShellNonblock.X86_64.arg,retEq,h.stack,h.arg]
    exact g.separate
  · simp only [ShellNonblock.X86_64.frame,ShellNonblock.X86_64.field,ShellNonblock.X86_64.privateBytes,ShellNonblock.X86_64.link,ShellNonblock.X86_64.arg,retEq,h.stack,h.arg]
    exact g.independent

structure AtReset (b : Word) (s : Cpu) (u : Cpu) (fd : Word) : Prop where
  pc : u.rip = ResetPC b
  live : u.ms = none
  keep : Kept s u
  stack : u.regs.rsp = outerLink s
  stored : Stored s u.mem fd
  arg : u.regs.rdi = context s
  resume : ret u = ResetRet b

theorem AtReset.area (h : AtReset b s u fd) (p : Word) (h₁ : ShellNoConnreset.X86_64.privateBytes u p) : work s p := by
  have z : Reset.privateBytes s p := by
    simp only [ShellNoConnreset.X86_64.frame,ShellNoConnreset.X86_64.field,ShellNoConnreset.X86_64.privateBytes,ShellNoConnreset.X86_64.link,ShellNoConnreset.X86_64.arg,ShellNoConnreset.X86_64.ret,h.stack,h.arg] at h₁
    exact h₁
  exact .inr (.inl z)

theorem enterReset (e : Boundary r b s) (h : AtReset b s u fd) :
    ShellNoConnreset.X86_64.Boundary r (ResetPC b) u := by
  have st := h.stored.1.1
  have g := e.reset
  have retEq : ShellNoConnreset.X86_64.ret u = ResetRet b := h.resume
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
    context := ?_
    aligned := ?_
    fieldR := ?_
    slot := ?_
    nativeStack := ?_
    separate := ?_
    independent := ?_ }
  · unfold ShellNoConnreset.X86_64.ImageLoaded
    rw [← g.codeImage]
    apply List.map_congr_left
    intro j hj
    apply congrArg UInt8.ofBitVec
    exact st _ fun hit => (e.resetFree _ hit).1 ⟨j,List.mem_range.mp hj,rfl⟩
  · simp only [ShellNoConnreset.X86_64.frame,ShellNoConnreset.X86_64.field,ShellNoConnreset.X86_64.privateBytes,ShellNoConnreset.X86_64.link,ShellNoConnreset.X86_64.arg,retEq,h.stack,h.arg]
    exact g.alignedStack
  · simp only [ShellNoConnreset.X86_64.frame,ShellNoConnreset.X86_64.field,ShellNoConnreset.X86_64.privateBytes,ShellNoConnreset.X86_64.link,ShellNoConnreset.X86_64.arg,retEq,h.stack,h.arg]
    exact g.stackExtent
  · simp only [ShellNoConnreset.X86_64.frame,ShellNoConnreset.X86_64.field,ShellNoConnreset.X86_64.privateBytes,ShellNoConnreset.X86_64.link,ShellNoConnreset.X86_64.arg,retEq,h.stack,h.arg]
    exact g.retSlot
  · simp only [ShellNoConnreset.X86_64.frame,ShellNoConnreset.X86_64.field,ShellNoConnreset.X86_64.privateBytes,ShellNoConnreset.X86_64.link,ShellNoConnreset.X86_64.arg,retEq,h.stack,h.arg]
    exact g.canonicalRet
  · simp only [ShellNoConnreset.X86_64.frame,ShellNoConnreset.X86_64.field,ShellNoConnreset.X86_64.privateBytes,ShellNoConnreset.X86_64.link,ShellNoConnreset.X86_64.arg,retEq,h.stack,h.arg]
    exact g.externalReturn
  · simp only [ShellNoConnreset.X86_64.frame,ShellNoConnreset.X86_64.field,ShellNoConnreset.X86_64.privateBytes,ShellNoConnreset.X86_64.link,ShellNoConnreset.X86_64.arg,retEq,h.stack,h.arg]
    exact g.retR
  · simp only [ShellNoConnreset.X86_64.frame,ShellNoConnreset.X86_64.field,ShellNoConnreset.X86_64.privateBytes,ShellNoConnreset.X86_64.link,ShellNoConnreset.X86_64.arg,retEq,h.stack,h.arg]
    exact g.bounds
  · simp only [ShellNoConnreset.X86_64.frame,ShellNoConnreset.X86_64.field,ShellNoConnreset.X86_64.privateBytes,ShellNoConnreset.X86_64.link,ShellNoConnreset.X86_64.arg,retEq,h.stack,h.arg]
    exact g.aligned
  · simp only [ShellNoConnreset.X86_64.frame,ShellNoConnreset.X86_64.field,ShellNoConnreset.X86_64.privateBytes,ShellNoConnreset.X86_64.link,ShellNoConnreset.X86_64.arg,retEq,h.stack,h.arg]
    exact g.fieldR
  · simp only [ShellNoConnreset.X86_64.frame,ShellNoConnreset.X86_64.field,ShellNoConnreset.X86_64.privateBytes,ShellNoConnreset.X86_64.link,ShellNoConnreset.X86_64.arg,retEq,h.stack,h.arg]
    exact g.slot
  · simp only [ShellNoConnreset.X86_64.frame,ShellNoConnreset.X86_64.field,ShellNoConnreset.X86_64.privateBytes,ShellNoConnreset.X86_64.link,ShellNoConnreset.X86_64.arg,retEq,h.stack,h.arg]
    exact g.nativeStack
  · simp only [ShellNoConnreset.X86_64.frame,ShellNoConnreset.X86_64.field,ShellNoConnreset.X86_64.privateBytes,ShellNoConnreset.X86_64.link,ShellNoConnreset.X86_64.arg,retEq,h.stack,h.arg]
    exact g.separate
  · simp only [ShellNoConnreset.X86_64.frame,ShellNoConnreset.X86_64.field,ShellNoConnreset.X86_64.privateBytes,ShellNoConnreset.X86_64.link,ShellNoConnreset.X86_64.arg,retEq,h.stack,h.arg]
    exact g.independent

end Libp2p.ShellUdpSocket.X86_64.Windows
