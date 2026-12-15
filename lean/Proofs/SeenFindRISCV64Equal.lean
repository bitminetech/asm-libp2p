import Proofs.SeenFindRISCV64Finish
import Proofs.SeenFindRISCV64Unique

noncomputable section
namespace Libp2p.SeenFind.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg11 reg12 put5 put6 put7 put11 put12)
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}




open ShellPollSet.RISCV64 (patchWord_outside)

theorem footprint (e : Boundary c p s) : Footprint c p s (expected c p s) := by
  intro a stack out
  have apart (i : Nat) (hi : i ≤ 16) (h : c.frameWord (c.slot i)) (j : Nat) (hj : j < 8) :
      a ≠ p.physical (c.slot i) + BitVec.ofNat 64 j := by
    rw [← e.contiguous _ (.inl h) j hj,Call.slot,address_offset]
    exact stack (i+j) (by omega)
  have dst (j : Nat) (hj : j < 8) : a ≠ p.physical c.output + BitVec.ofNat 64 j := by
    rw [← e.contiguous _ (.inr rfl) j hj]; exact out j hj
  unfold expected spills
  rw [patchWord_outside _ _ _ _ dst,patchWord_outside _ _ _ _ dst,
    patchWord_outside _ _ _ _ (apart 16 (by decide) (slot16 c)),
    patchWord_outside _ _ _ _ (apart 8 (by decide) (slot8 c)),
    patchWord_outside _ _ _ _ (apart 0 (by decide) (slot0 c))]

theorem verified (e : Boundary c p s) :
    ∃ f, Run c p s f ∧ Stable p s f ∧ f.regs.get? .PC = some c.caller ∧
      f.regs.get? .x2 = some c.stack ∧ f.regs.get? .x1 = some c.caller ∧
      f.regs.get? .x10 = some 0#64 ∧ mappedBytes (p.view f) c.output 8 = reference c.q ∧
      f.mem = (expected c p s).mem ∧ Footprint c p s f ∧ Safe c ∧
      (events c).length ≤ (10*c.q.count+22)*c.q.entries.length+40 := by
  obtain ⟨t,h⟩ := invoke e
  obtain ⟨f,post,stable,pc,sp,lr,status,mem⟩ := finish e h
  obtain ⟨u,staged,body⟩ := h.start
  have cb := nested e staged
  refine ⟨f,⟨_,_,staged.run,cb,body,h.live.pc,post⟩,stable,pc,sp,lr,status,?_,mem,?_,safe e cb,?_⟩
  · have maps : p.view f = p.view (expected c p s) := by simp only [Placement.view,mem]
    rw [maps]
    exact mapped_saved_word p (result c p s) _ _ (e.contiguous _ (.inr rfl))
  · intro a hs ho
    rw [mem]; exact footprint e a hs ho
  · have := h.bound
    simp only [events,before,afterCall,List.length_append,List.length_cons,List.length_nil]
    omega

theorem publicTrace : PublicTraceClaim := by
  intro c d p s t es et layout base stack job query output
  obtain ⟨_,left,_⟩ := verified es
  obtain ⟨_,right,_⟩ := verified et
  refine ⟨_,_,left,right,?_⟩
  obtain ⟨cells,records,len,needle,names⟩ := IdxFind.same_addresses layout d.node
  simp only [events,before,afterCall,Call.slot,Call.frameBase,inner,
    IdxFind.RISCV64.publicTrace,IdxFind.RISCV64.loopTrace,job,query,output,stack,base,
    IdxFind.proposal,cells,records,len,needle,names]

theorem equal : Discv5.Baseline.Equal requirements := by
  have mem : MemoryClaim := by
    intro c p s e
    obtain ⟨_,run,_,_,_,_,_,_,_,outside,ok,_⟩ := verified e
    exact ⟨_,run,outside,ok⟩
  have effects : EffectsClaim := by
    intro c p s e
    obtain ⟨_,run,stable,pc,sp,lr,_,_,mods,_⟩ := verified e
    exact ⟨_,run,stable,pc,sp,lr,mods⟩
  refine ⟨?_,⟨?_,IdxFind.RISCV64.equal⟩,mem,?_,⟨mem,effects⟩,publicTrace,?_,
    ⟨by decide +kernel,publicTrace⟩,effects⟩
  all_goals
    intro c p s e
    obtain ⟨t,run,stable,pc,sp,lr,status,value,mods,_,_,bound⟩ := verified e
  · exact ⟨t,run,status,value,outcome e.valid⟩
  · exact ⟨t,run,stable,pc,sp,lr⟩
  · exact ⟨t,run,bound,fun _ other => unique other run⟩
  · exact ⟨t,run,status,value,mods⟩

end Libp2p.SeenFind.RISCV64
