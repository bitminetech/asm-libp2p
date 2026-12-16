import Proofs.ChunkTakeRISCV64Nested
noncomputable section
namespace Libp2p.ChunkTake.RISCV64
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


theorem resume (ok : complete c.q) (e : Boundary c p s) (h : Staged c p s t)
    (st : HeapFree.RISCV64.Stable p t u)
    (pc : u.regs.get? .PC = some c.leaf.caller)
    (mem : u.mem = (HeapFree.RISCV64.result c.leaf p t).mem) :
    Live c p s u 39 ∧ loadWord p u c.frame = c.caller ∧
    u.mem = (result c p s).mem ∧ Footprint c p s u := by
  have foot := HeapFree.RISCV64.footprint (boundary e h) mem
  have all : Footprint c p s u := by
    intro a out
    rw [foot a (fun _ x => out _ (.inl x)),h.mem]
    exact outside e _ out
  refine ⟨⟨h.stable.callee st,?_,pc⟩,?_,?_,all⟩
  · intro i hi
    have fit : image.length ≤ executableExtent := by decide +kernel
    have text := region_contains_offset _ e.textValid i (Nat.lt_of_lt_of_le hi fit)
    have same := all (p.physical (c.base+word i)) (fun _ z => e.apart _ z _ (.inl text))
    change (u.mem[(p.physical (c.base+word i)).toNat]?).getD 0 = _
    rw [same]
    exact e.image i hi
  · refine Eq.trans ?_ (savedLink e)
    unfold loadWord
    apply mapped_equal
    intro i hi
    have away (x : Address) (hx : c.leaf.owned x) :
        p.physical (address c.frame i) ≠ p.physical x := by
      intro eq
      have same := e.injective _ _ (.inr (.inl (frameByte e hi))) (.inl hx) eq
      exact e.disjoint _ hx (same ▸ frameByte e hi)
    change (u.mem[(p.physical (address c.frame i)).toNat]?).getD 0 =
      ((saved c p s).mem[(p.physical (address c.frame i)).toNat]?).getD 0
    rw [foot _ away,h.mem]
  · rw [mem,result]
    simp only [reference,if_pos ok]
    have hmem := h.mem
    dsimp only [saved] at hmem
    have same := HeapFree.RISCV64.sameWrites p c.state hmem (HeapFree.reference c.q.heap)
    dsimp only [HeapFree.RISCV64.result,Call.leaf,HeapFree.expected,id]
    exact same

end Libp2p.ChunkTake.RISCV64
