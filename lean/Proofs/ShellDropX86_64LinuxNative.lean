import Proofs.ShellDropX86_64LinuxExit
namespace Libp2p.ShellDrop.X86_64.Linux
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)
open PeerEvict.X86_64 (Stable readStored)
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
variable {r : Rights} {b : Word} {s t u v : Cpu} {m n : Mem} {l : Lease} {q : Request}
open ShellConnEvent

theorem combine (x : Kept s u) (y : Kept u v) : Kept s v := by
  obtain ⟨a,b,c,d,f,g,h,i,j⟩ := x
  obtain ⟨a',b',c',d',f',g',h',i',j'⟩ := y
  exact ⟨a'.trans a,b'.trans b,c'.trans c,d'.trans d,f'.trans f,g'.trans g,h'.trans h,i'.trans i,j'.trans j⟩

theorem ready (e : Boundary r b s l q) (h : AtClose b s l q u) :
    CloseReady r b l u := by
  obtain ⟨ip,alive,_,stk,mem,fd,back⟩ := h
  refine ⟨e.sole,ip,alive,fd,by rw [stk];exact e.stackAlignment,
    by rw [ip];exact e.apiCode,back,?_,by decide +kernel,by decide +kernel⟩
  rw [mem]
  exact loaded e (resultOK e)

theorem completed (h : AtClose b s l q u) (reply : Reply u v) :
    v.rip = resume b ∧ v.ms = none ∧ Kept s v ∧ v.regs.rsp = frame s ∧ FinalMemory s q v.mem := by
  obtain ⟨ip,_,held,stk,mem,_,back⟩ := h
  refine ⟨?_,reply.live,combine held reply.keep,?_,?_⟩
  · rw [reply.resume,ip];simp [api,resume,BitVec.add_assoc]
  · exact reply.stack.trans stk
  · intro p _;rw [reply.memory,mem]

end Libp2p.ShellDrop.X86_64.Linux
