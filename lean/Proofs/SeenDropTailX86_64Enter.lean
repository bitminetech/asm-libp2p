import Proofs.SeenDropTailTransport
import Proofs.SeenDropTailX86_64Start
namespace Libp2p.SeenDropTail.X86_64
open X86 hiding Region
open TopicGet.Scan.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 50000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false

variable {m n : Mem} {r : Rights} {b : Val} {s t u : Cpu} {q : Request}



theorem stable (h : Ready b s t q) :
    Stable (Region s.regs.rcx 8) s.mem t.mem := by
  obtain ⟨_,_,_,_,_,_,_,mem⟩ := h
  rw [mem]
  have refl : Stable (Region s.regs.rcx 8) s.mem s.mem := fun _ _ => rfl
  exact refl.word (fun _ x => x)

theorem returnWord (e : Boundary r b s q) (h : Ready b s t q) : ret t = ret s := by
  unfold ret
  rw [h.2.2.2.1]
  exact (stable h).read (fun _ hr ha => (e.apart _ (.inl ha)).2.1 hr)

theorem enter (e : Boundary r b s q) (nz : q.used ≠ 0) (h : Ready b s t q) :
    IdxDel.X86_64.Boundary r (b+15) t q.del := by
  have d := e.inner nz
  have st := stable h
  have retEq : IdxDel.X86_64.ret t = IdxDel.X86_64.ret s := returnWord e h
  obtain ⟨pc,live,_,sp,idx,key,tab,_⟩ := h
  refine ⟨d.valid,pc,live,?_,d.code,d.extent,d.branch,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · unfold IdxDel.X86_64.ImageLoaded
    rw [← e.body]
    apply List.map_congr_left
    intro i hi
    exact congrArg UInt8.ofBitVec (st _ (e.bodyApart i (List.mem_range.mp hi)))
  · rw [idx,key,tab]; exact d.layout
  · rw [sp]; exact d.retSlot
  · rw [sp]; exact d.alignedStack
  · rw [idx,key,tab]
    refine transfer d.valid d.data e.separate ?_ ?_ st
    · intro x hx
      exact st.read (by rintro _ ⟨j,hj,rfl⟩; exact hx j hj)
    · intro x hx
      apply congrArg (fun w : Val => w.setWidth 32)
      exact Mem.readN_congr _ _ _ 4 (fun j hj => st _ (hx j hj))
  · rw [key]; exact d.header
  · rw [idx]; exact d.slot
  · rw [idx]; exact d.writes
  · rw [tab]; exact d.rows
  · rw [sp]; exact d.readReturn
  · rw [retEq]; exact d.canonicalRet
  · unfold IdxDel.X86_64.owned
    rw [idx,sp,key,tab,retEq]
    exact d.separate
  · rw [retEq]; exact d.outside

end Libp2p.SeenDropTail.X86_64
