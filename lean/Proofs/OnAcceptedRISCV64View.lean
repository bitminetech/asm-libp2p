import Proofs.ConnNewRISCV64Reads
import Proofs.OnAcceptedAllocated
import Proofs.ConnNewRISCV64Changes
noncomputable section
namespace Libp2p.OnAccepted.RISCV64
open Libp2p.ConnNew.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}



open SeenFind (AtByte)

theorem view (e : Boundary c p s) (tcp : c.q.flags = 0) :
    View (loadWord p) c.state c.actions c.q (result c p s) ((loadWord p) s (c.state+1296)) := by
  apply readAllocation (storeWord p) (loadWord p) (reserve c p) (buffer c p) c.state c.actions
    c.q (setupMem c p s) _ tcp (checkedValue e) (fun _ => latest e _ (outputW c) 0) (heapSlot e)
    (heapHeader e) (heapFixed e 1296 (by decide))
  intro nz m a d w ha hd
  obtain ⟨i,rfl,hi,lo,split⟩ := locate e.valid nz hd
  have bound := ConnNew.range e.valid (ConnNew.inside nz)
  have fit : (ConnNew.slot c.q).toNat+8 ≤ c.q.heap.extent := by unfold HeapAlloc.Request.extent; omega

  refine preserved e (stateW hi) ?_ ?_ _
  · intro x g
    rcases ha with rfl|rfl|rfl
    · exact .inr (.inr (outputPart e g))
    · exact .inr (.inl (headerPart e nz g))
    · exact .inr (.inl (statePart e (i:=1296) (fixed e.valid (by decide)) g))
  intro x g j
  rcases ha with rfl|rfl|rfl
  · exact e.separate _ (outputPart e g) (statePart e hi.2 j)
  · rw [show c.state+ConnNew.slot c.q = c.state+word (ConnNew.slot c.q).toNat by simp [word]] at g
    rcases split with h|h
    · exact apart e.valid h fit _ _ j g
    · exact apart e.valid h hi.2 _ _ g j
  · exact apart e.valid (i:=1296) lo hi.2 _ _ g j

end Libp2p.OnAccepted.RISCV64
