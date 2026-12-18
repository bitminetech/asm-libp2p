import Proofs.OnOpenStreamX86_64CopyFrame
import Proofs.OnOpenStreamX86_64PathPrepareCopy
import Proofs.HeapAllocX86_64Memory
import Proofs.OnOpenStreamX86_64CopyJob
namespace Libp2p.OnOpenStream.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}


variable {m n : Mem}
open StreamQueue.X86_64 (weaken self)

theorem copyCall (e : Boundary r b s q) (sel : selected q) (d : Live s t (b+191))
    (mem : t.mem = allocate b s q) (dst : out t = allocation q) :
    ∃ u w, Part r b s q prepareCopyPath t u ∧ Piece r b s q u w .copy ∧
      Live s w (b+258) ∧ Copied b s q w.mem ∧
      Stable (Region (ptr s) q.extent) (write (copyMem b s q) (link s) (b+258)) w.mem := by
  obtain ⟨u,part,pc,running,sp,held,memory,p0,p1,p2⟩ := stepPrepareCopy e d mem (allocatedSafe e sel.1) (heapSlot80 e sel.1) dst
  have passed : u.mem = write (copyMem b s q) (link s) (b+258) := memory
  have back : ret u = (b+258) := by
    unfold ret
    rw [sp,passed]
    exact stored _ _ _
  have args : copyArgs b s u q := ⟨⟨pc,running,sp,back,p0,p1,passed,held.2.2.2.2.2.2.2.2.2.1⟩,p2⟩
  have en := e.copyEntry sel u args
  have job := jobRead e sel.1 p0 passed
  obtain ⟨w,_,run,_,⟨site,status,top,k0,k1,k2,k3,k4,k5,_⟩,⟨_,shadow⟩,_⟩ := CopyFrame.compactExecution en
  have ambientEq := CopyFrame.preserved run
  simp only [CopyFrame.ambient,Prod.mk.injEq] at ambientEq
  have live : Live s w (b+258) := by
    exact ⟨site.trans back,status,by rw [top,sp,link,BitVec.sub_add_cancel],
      keepChain held ⟨k0,k1,k2,k3,k4,k5,ambientEq⟩⟩
  unfold Copy.X86_64.expected at shadow
  rw [job,p1,p2,passed] at shadow
  refine ⟨u,w,part,⟨sel,args,en,run⟩,live,shadow,?_⟩
  intro x away
  have same := shadow x.toNat x.isLt
  have h : ¬Copy.Within (ptr s+allocation q).toNat (bytes q) x.toNat :=
    fun h => away (copyInside e.valid sel h)
  simp at h
  simp [Copy.runJob,Copy.resolve,Copy.withinExtent,copyJob,Copy.reference,h,Copy.X86_64.byteView] at same
  rw [if_neg (by unfold Copy.Within; omega)] at same
  exact congrArg UInt8.toBitVec same

end Libp2p.OnOpenStream.X86_64
