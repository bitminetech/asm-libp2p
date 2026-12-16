import Proofs.ScoreDuplicateX86_64Writes
import Proofs.ScoreDuplicateX86_64Calls
import Proofs.ScoreDuplicateX86_64Return
namespace Libp2p.ScoreDuplicate.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 5200000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}


variable {m n : Mem}
open StreamQueue.X86_64 (weaken self)



theorem deliveryResume (h : Held s u)
    (atSite : AtCall s u (b-240) (b+127) (ptr s) (frame s+24) (accepted b s q))
    (abi : ScoreDelivery.X86_64.ABI u t) : Resume s t (b+127) := by
  obtain ⟨pc,sp,run,regs⟩ := abi
  refine ⟨pc.trans atSite.ret,run,by rw [sp,atSite.sp,link]; bv_omega,?_⟩
  unfold Held Kept at h
  simp only [ScoreDelivery.X86_64.saved,Prod.mk.injEq] at regs
  obtain ⟨a,b,c,d,e,f,g,i,vec,mm⟩ := regs
  simp [Retained,a,b,c,d,e,f,g,i,mm,h]
  intro j n0 n1 n2 n3
  have eq := congrArg (fun v : Xmms => v.get j) vec
  cases j <;> first | contradiction | exact eq.trans (by simp [Cpu.getXmm,h])

theorem invalidResume (h : Held s u)
    (atSite : AtCall s u (b+15184) (b+158) (ptr s) (frame s+24) (rejected b s q))
    (abi : ScoreInvalid.X86_64.ABI (b+15184) u t (reject q)) : Resume s t (b+158) := by
  unfold ScoreInvalid.X86_64.ABI at abi
  split at abi
  · obtain ⟨pc,sp,run,w,ready,regs,vec,fs,gs,mm,_⟩ := abi
    obtain ⟨_,_,_,_,_,_,kept⟩ := ready
    unfold ScoreInvalid.X86_64.Kept at kept
    unfold Held Kept at h
    refine ⟨pc.trans atSite.ret,run,by rw [sp,atSite.sp,link]; bv_omega,?_⟩
    have rbx : t.regs.rbx = w.regs.rbx := regs .rbx (by simp)
    have rbp : t.regs.rbp = w.regs.rbp := regs .rbp (by simp)
    have r12 : t.regs.r12 = w.regs.r12 := regs .r12 (by simp)
    have r13 : t.regs.r13 = w.regs.r13 := regs .r13 (by simp)
    have r14 : t.regs.r14 = w.regs.r14 := regs .r14 (by simp)
    have r15 : t.regs.r15 = w.regs.r15 := regs .r15 (by simp)
    simp [Retained,rbx,rbp,r12,r13,r14,r15,fs,gs,mm,kept,h]
    intro j n0 n1 _ _
    exact (vec j n0 n1).trans (by simp [Cpu.getXmm,kept,h])
  · obtain ⟨k,pc,sp,run⟩ := abi
    refine ⟨pc.trans atSite.ret,run,by rw [sp,atSite.sp,link]; bv_omega,?_⟩
    unfold ScoreInvalid.X86_64.Kept at k
    unfold Held Kept at h
    simp [Retained,Vectors,Cpu.getXmm,k,h]

end Libp2p.ScoreDuplicate.X86_64
