import Proofs.McDropTailX86_64Free
namespace Libp2p.McDropTail.X86_64
open X86 hiding Region
open TopicGet.Scan.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 50000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false

variable {m n : Mem} {r : Rights} {b : Val} {s t u : Cpu} {q : Request}




theorem delEntry (e : Boundary r b s q) (nz : q.used ≠ 0) (h : ToDel b s t q) :
    IdxDel.X86_64.Boundary r (b-1744) t q.del := by
  have d := e.del nz
  have retEq := delReturn h
  obtain ⟨⟨live,_⟩,sp,pc,idx,key,tab,mem⟩ := h
  have st : Stable (prior s q) s.mem t.mem := mem.symm ▸ pushed s b q
  change t.regs.rdi = cells (ptr s) q at idx
  change t.regs.rsi = arg s+8 at key
  obtain ⟨al,fit,rd⟩ := stackSlot e
  refine ⟨d.valid,pc,live,?_,d.code,d.extent,d.branch,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · unfold IdxDel.X86_64.ImageLoaded
    rw [← d.codeImage]
    apply List.map_congr_left
    intro i hi
    exact congrArg UInt8.ofBitVec (st _ (e.delCode i (List.mem_range.mp hi)))
  · rw [idx,key,tab]; exact d.layout
  · rw [sp]; exact fit
  · rw [sp]; exact al
  · rw [idx,key,tab]
    refine transferred d.valid e.inputs d.data (fun _ h => keep st h) ?_ st
    intro x hx
    apply congrArg (fun w : Val => w.setWidth 32)
    exact Mem.readN_congr _ _ _ 4 (fun j hj => st _ (hx j hj))
  · rw [key]; exact d.header
  · rw [idx]; exact d.slot
  · rw [idx]; exact d.writes
  · rw [tab]; exact d.rows
  · rw [sp]; exact rd
  · rw [retEq]; exact e.afterDel
  · unfold IdxDel.X86_64.owned
    rw [idx,sp,key,tab,retEq]
    intro a ha
    have prev := d.separate a ha
    refine ⟨prev.1,?_,prev.2.2.1,prev.2.2.2.1,?_⟩
    · rintro ⟨i,hi,rfl⟩
      exact (e.stackApart _ ⟨i,by omega,rfl⟩).2 ha
    · rintro ⟨i,hi,eq⟩
      have z : i = 0 := by omega
      subst i
      simp at eq
      exact (e.apart _ (.inr ha)).2.1 ⟨97,by decide,eq⟩
  · rw [retEq]
    intro i hi
    have bound : ∀ j ∈ IdxDel.X86_64.offsets, j < 205 := by decide +kernel
    have := bound i hi
    intro eq
    have eq' := congrArg BitVec.toNat eq
    simp [BitVec.toNat_add,BitVec.toNat_sub] at eq'
    omega

end Libp2p.McDropTail.X86_64
