import Proofs.GSPushRISCV64Call
noncomputable section
namespace Libp2p.GSPush.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 reg29 reg30 reg31 put31 put28 put29 put30)
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}




def Good (c : Call) (xs : List Observation) : Prop :=
  ∀ o ∈ xs, ∀ a n, o.data = some (a,n) → c.readable a n

theorem Good.append {l r} (g : Good c l) (h : Good c r) : Good c (l++r) :=
  fun o ho => (List.mem_append.mp ho).elim (g o) (h o)

theorem Good.nil : Good c [] := by simp [Good]

theorem safe (e : Boundary c p s) (run : Run c p s t) : Safe c := by
  obtain ⟨_,_,_,bd,_⟩ := run
  have h1 : c.readable c.frame 8 := ⟨rfl,.inr (.inl rfl)⟩
  have h2 : c.readable (c.input+8) 8 := ⟨rfl,.inr (.inr (.inl rfl))⟩
  have h3 : c.readable c.input 8 := ⟨rfl,.inl rfl⟩
  have cell (a : Word) (ha : Cell c.state c.q a) : c.readable a 8 := ⟨rfl,.inr (.inr (.inr ha))⟩
  have h4 := cell (record c.state c.q) (tagSlot e.valid)
  have h8 := cell (record c.state c.q+72) (peerCell e.valid _ 72 (by decide) (by decide))
  have h11 := cell (record c.state c.q+80) (peerCell e.valid _ 80 (by decide) (by decide))
  have h14 := cell (c.state+1312) (headerCell e.valid _ 1312 (by decide) (by decide))
  have h20 := cell (c.state+720) (headerCell e.valid _ 720 (by decide) (by decide))
  have h24 := cell (chunk c.state c.q+8) (chunkCell e.valid _)
  refine ⟨?_,?_⟩
  case refine_2 =>
    intro no
    rw [if_neg no] at bd
    exact HeapFree.RISCV64.safe bd.1
  change Good c (before c ++ afterCall c)
  apply Good.append
  · unfold before
    apply Good.append
    · unfold gates
      apply Good.append
      · simp [Good,tagPhase,event] <;> exact ⟨h1,h2,h4⟩
      split
      · exact Good.nil
      next yes =>
        apply Good.append
        · simpa [Good,flagsPhase,event] using h8
        split
        · exact Good.nil
        next flag =>
          apply Good.append
          · simpa [Good,peerPhase,event] using h11
          split
          · exact Good.nil
          next outbound =>
            have rdy : ready c.q := ⟨Classical.byContradiction yes,flag,outbound⟩
            have h19 := cell (stream c.state c.q+104) (streamCell e.valid rdy _ 104 (by decide) (by decide))
            simp [Good,sizePhase,event] <;> exact ⟨h14,h19,h20⟩
    split
    · next ok =>
      have h19 := cell (stream c.state c.q+104) (streamCell e.valid ok.1 _ 104 (by decide) (by decide))
      have h26 := cell (stream c.state c.q+96) (streamCell e.valid ok.1 _ 96 (by decide) (by decide))
      have h31 := cell (link c.state c.q) (linkCell e.valid ok _)
      unfold appendTrace
      apply Good.append
      · apply Good.append
        · simp [Good,chunkPhase,event] <;> exact ⟨h3,h24,h26⟩
        split <;> simp [Good,emptyPhase,fullPhase,event]
      simp [Good,attachPhase,event] <;> exact ⟨h31,h26,h19,h2⟩
    simpa [Good,releasePhase,event] using h2
  simpa [Good,afterCall,event] using h1
end Libp2p.GSPush.RISCV64
