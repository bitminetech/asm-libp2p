import Proofs.ShellUdpSocketX86_64WindowsDone
namespace Libp2p.ShellUdpSocket.X86_64.Windows
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)
open PeerEvict.X86_64 (Stable readStored)
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
variable {r : Rights} {b : Word} {s t u v : Cpu} {m n : Mem} {fd : Word} {err : Code}

variable {post : Post} {cost : Nat}

theorem suppress (e : Boundary r b s) (introPost : Valid post)
    (h : AtReset b s u fd) (valid : fd ≠ invalid) (bound : cost ≤ 36) :
    Suppress r b s post u fd cost := by
  have entry := enterReset e h
  have arg : ShellNoConnreset.X86_64.initial u = fd := by
    unfold ShellNoConnreset.X86_64.initial ShellNoConnreset.X86_64.field
    rw [h.arg]
    exact h.stored.2
  obtain ⟨y,seg,readyOp,sent⟩ := ShellNoConnreset.X86_64.send entry
  rw [arg] at readyOp
  refine ⟨entry,arg,y,seg,readyOp,fun _ g => ShellNoConnreset.X86_64.segment_unique g seg rfl,?_⟩
  intro v rc err mode last reply
  obtain ⟨t,tail,abi,out,foot,limit⟩ := ShellNoConnreset.X86_64.complete entry sent reply
  refine ⟨t,tail,abi,out,foot,limit,?_⟩
  have len := limit.1
  have stableWork : Stable (work s) u.mem t.mem :=
    fun x hx => foot x (fun g => hx (h.area _ g))
  have keep := h.stored.work e stableWork
  have pc' : t.rip = ResetRet b := abi.2.1.trans h.resume
  have sp' : t.regs.rsp = frame s := by
    rw [abi.2.2.1,h.stack,geometry]
  have back : Resumed s t (ResetRet b) :=
    ⟨pc',abi.2.2.2,combine h.keep abi.1,sp',keep.1⟩
  obtain ⟨z,g,endState,value⟩ := ignoreSetup e back keep.2
  refine ⟨z,g,conclude e introPost endState (ans:=ready fd) value ⟨valid,rfl⟩ ?_⟩
  simp only [ignoreTrace,List.length_cons,List.length_nil]
  omega

theorem configure (e : Boundary r b s) (introPost : Valid post)
    (h : AtSetup b s u fd) (valid : fd ≠ invalid) (bound : cost ≤ 16) :
    Configure r b s post u fd cost := by
  have entry := enterSetup e h
  have arg : ShellNonblock.X86_64.initial u = fd := by
    unfold ShellNonblock.X86_64.initial ShellNonblock.X86_64.field
    rw [h.arg]
    exact h.stored.2
  obtain ⟨y,seg,readyOp,sent⟩ := ShellNonblock.X86_64.send entry
  rw [arg] at readyOp
  refine ⟨entry,arg,y,seg,readyOp,fun _ g => ShellNonblock.X86_64.segment_unique g seg rfl,?_⟩
  intro v rc err mode last reply
  obtain ⟨t,tail,abi,out,foot,limit⟩ := ShellNonblock.X86_64.complete entry sent reply
  refine ⟨t,tail,abi,out,foot,limit,?_⟩
  have len := limit.1
  have stableWork : Stable (work s) u.mem t.mem :=
    fun x hx => foot x (fun g => hx (h.area _ g))
  have keep := h.stored.work e stableWork
  have pc' : t.rip = SetupRet b := abi.2.1.trans h.resume
  have sp' : t.regs.rsp = frame s := by
    rw [abi.2.2.1,h.stack,geometry]
  have back : Resumed s t (SetupRet b) :=
    ⟨pc',abi.2.2.2,combine h.keep abi.1,sp',keep.1⟩
  have result := out.1
  by_cases ok : rc = 0
  · simp only [winsock,ShellNonblock.reference,if_pos ok] at result ⊢
    obtain ⟨z,g,endState⟩ := acceptSetup e back keep.2 result
    refine ⟨rfl,z,g,suppress e introPost endState valid ?_⟩
    simp only [acceptTrace,List.length_cons,List.length_nil]
    omega
  · simp only [winsock,ShellNonblock.reference,if_neg ok] at result ⊢
    have ne : t.regs.rax ≠ 0 := by rw [result];decide
    obtain ⟨z,g,wait,value⟩ := denySetup e back keep.2 ne
    refine ⟨rfl,z,g,cleanup e introPost wait value valid err ?_⟩
    simp only [denyTrace,List.length_cons,List.length_nil]
    omega

end Libp2p.ShellUdpSocket.X86_64.Windows
