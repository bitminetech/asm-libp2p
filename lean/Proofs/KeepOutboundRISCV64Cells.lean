import Proofs.KeepOutboundRISCV64Regions
import Proofs.MuxRstRISCV64Support

namespace Libp2p.KeepOutbound.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline
open Discv5.RISCV64.LinuxRAM hiding Placement
open Reference.KeepOutbound
open VarintLength.RISCV64 (patchWord applyPeerWrites applyPeerWrites_regs put_patch_commute
  mappedBytes_peers patchWord_commute_peers address_offset patchWord_mem_congr)
set_option maxHeartbeats 4500000
set_option maxRecDepth 7000

variable {c : Call} {p : Mapping} {s t u : Machine}
  {saved : Fin 13 → Address} {i j : Fin 83}


open MuxRst.RISCV64 (patchU32 patchU32_outside)
variable {k l : Nat} {ps : List Peer} {v : Peer}

open VarintLength.RISCV64 (patchByte)
open MplexHeader.RISCV64 (mapped_equal)

set_option linter.unusedSimpArgs false in
theorem patchCell_byte (s : Machine) (physical : Address) (value : Peer) (i : Nat) (bound : i < 4) :
    (patchU32 s physical value).mem[(physical + N i).toNat]? =
      some ((value >>> (8 * i)).setWidth 8) := by
  have range : List.range 4 = [0, 1, 2, 3] := rfl
  have choices : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases choices with rfl | rfl | rfl | rfl <;>
    simp only [N,patchU32,range,List.foldl_cons,List.foldl_nil,patchByte,Std.ExtHashMap.getElem?_insert]
  all_goals simp only [beq_iff_eq,BitVec.toNat_inj,BitVec.add_right_inj,reduceCtorEq,if_false,if_true,Nat.reduceMul,BitVec.ushiftRight_zero]
  all_goals simp

theorem afterCell (e : Entry c p s saved) (t : Machine) (hk : k < c.input.peers.length) (v : Peer) :
    mappedBytes (p.view (patchU32 t (p.physical (c.cell k)) v)) (c.cell k) 4 = v := by
  let ram := p.view (patchU32 t (p.physical (c.cell k)) v)
  have lane (i : Nat) (hi : i < 4) :
      ram.byteAt (c.cell k + N i) = v.extractLsb' (8 * i) 8 := by
    change ((patchU32 t _ v).mem[(p.physical (c.cell k + N i)).toNat]?).getD 0 = _
    rw [e.cellContiguous k hk i hi,patchCell_byte t _ _ i hi];rfl
  have b0 : ram.byteAt (c.cell k) = v.extractLsb' 0 8 := by simpa [N] using lane 0 (by decide)
  change mappedBytes ram (c.cell k) 4 = _
  simp only [mappedBytes, BitVec.add_assoc]
  rw [b0,show 1#64 + 1#64 = 2#64 by decide,show 1#64 + 2#64 = 3#64 by decide,
    lane 1 (by decide),lane 2 (by decide),lane 3 (by decide)]
  simp only [Nat.reduceMul,BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 24 = 16 + 8),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 16 = 8 + 8),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 8 = 0 + 8), BitVec.extractLsb'_eq_self]

theorem cellDistinct (e : Entry c p s saved) (hl : l < c.input.peers.length)
    (hk : k < c.input.peers.length) (ne : k ≠ l) (i : Nat) (hi : i < 4) (j : Nat) (hj : j < 4) :
    p.physical (c.cell l + N i) ≠ p.physical (c.cell k) + N j := by
  rw [← e.cellContiguous k hk j hj,Call.cell,Call.cell,address_offset,address_offset]
  have small := e.small
  intro eq
  have := e.injective (arrayRegion c) (by simp [regions]) (4 * l + i)
    (by change _ < 262144;omega) (4 * k + j) (by change _ < 262144;omega) eq
  omega

theorem Contents.set (h : Contents c p t ps) (e : Entry c p s saved) (hk : k < c.input.peers.length)
    (v : Peer) (len : ps.length = c.input.peers.length) :
    Contents c p (patchU32 t (p.physical (c.cell k)) v) (ps.set k v) := by
  intro l w hl
  rw [List.getElem?_set] at hl
  by_cases eq : k = l
  · subst l
    have lt : k < ps.length := len.symm ▸ hk
    simp [lt] at hl
    rw [afterCell e _ hk,hl]
  · simp [eq] at hl
    have lt : l < c.input.peers.length := len ▸ (List.getElem?_eq_some_iff.mp hl).choose
    rw [← h l w hl]
    apply mapped_equal
    intro i hi
    change ((patchU32 t _ v).mem[(p.physical (c.cell l + N i)).toNat]?).getD 0 = _
    rw [patchU32_outside _ _ _ _ (cellDistinct e lt hk eq i hi)];rfl

theorem Saved.set (h : Saved c p saved t) (e : Entry c p s saved) (hk : k < c.input.peers.length) (v : Peer) :
    Saved c p saved (patchU32 t (p.physical (c.cell k)) v) := by
  intro l
  rw [← h l]
  apply mapped_equal
  intro i hi
  have addr := slot_span e (slotOf l) i hi
  change ((patchU32 t _ v).mem[(p.physical (c.slot (slotOf l) + N i)).toNat]?).getD 0 = _
  rw [patchU32_outside _ _ _ _ (ApartCell e (by simp [regions]) (Ne.symm arrayStack) addr hk)]
  rfl

theorem Outside.set (h : Outside c p s t) (hk : k < c.input.peers.length) (v : Peer) :
    Outside c p s (patchU32 t (p.physical (c.cell k)) v) := by
  intro a no
  rw [patchU32_outside _ _ _ _ (fun i hi eq => no (.inr ⟨k,hk,i,hi,eq⟩))]
  exact h a no

end Libp2p.KeepOutbound.RISCV64
