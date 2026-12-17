import Proofs.ShellDropX86_64WindowsExit
namespace Libp2p.ShellDrop.X86_64.Windows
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
  have lo := e.stackExtent
  have al := e.stackAlignment
  have hi := e.retSlot
  have pos : (link s).toNat = s.regs.rsp.toNat - 48 := by
    have h : link s = s.regs.rsp - 48 := by simp [link,frame,BitVec.sub_eq_add_neg,BitVec.add_assoc]
    rw [h,BitVec.toNat_sub_of_le (by rw [BitVec.le_def];exact lo)]
    rfl
  refine ⟨e.sole,ip,alive,fd,by rw [stk,pos];omega,
    by rw [ip];exact e.apiCode,back,by rw [stk];exact e.linkR,by rw [stk,pos];omega,?_⟩
  rw [stk,show link s+8 = frame s by simp [link,BitVec.sub_eq_add_neg,BitVec.add_assoc]]
  exact e.shadow.1

theorem completed (h : AtClose b s l q u) (reply : Reply u v) :
    v.rip = resume b ∧ v.ms = none ∧ Kept s v ∧ v.regs.rsp = frame s ∧ FinalMemory s q v.mem := by
  obtain ⟨ip,_,held,stk,mem,_,back⟩ := h
  refine ⟨?_,reply.live,combine held reply.keep,?_,?_⟩
  · exact reply.resume.trans back
  · rw [reply.stack,stk];simp [link,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · intro p outside
    have save : Stable (body s) (result s q) u.mem := by
      rw [mem]
      exact (show Stable (body s) (result s q) (result s q) from fun _ _ => rfl).word
        (fun _ hit => by obtain ⟨j,hj,pj⟩ := hit;exact ⟨j,by omega,pj⟩)
    apply Eq.trans _ (save _ outside)
    apply reply.home
    rintro ⟨j,hj,pj⟩
    rw [stk] at pj
    exact outside ⟨8+j,by omega,by simpa [BitVec.ofNat_add,BitVec.add_assoc] using pj⟩

end Libp2p.ShellDrop.X86_64.Windows
