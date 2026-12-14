import Proofs.KeepOutboundRISCV64Cells
import Proofs.KeepOutboundRISCV64CellRAM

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

theorem stableCell (st : Stable p s t) (a : Address) (v : Peer)
    (within : ∀ i < 4, p.ordinary (a + N i)) :
    Stable p s (patchU32 t a v) := by
  unfold patchU32
  generalize hx : List.range 4 = indices
  have valid : ∀ i ∈ indices, i < 4 := by rw [← hx]; simp
  clear hx
  induction indices generalizing t with
  | nil => exact st
  | cons i rest ih =>
    apply ih
    · exact ⟨⟨st.1.regs, st.1.tags, st.1.output, st.1.cycles, st.1.choices⟩,
        st.2.trans (RAMFrame.insert (within i (valid i (by simp))) _)⟩
    · intro j member;exact valid j (by simp [member])

theorem keepCell {r : GPR} {x : Address} (h : r.get t x) : r.get (storeCell c p i t k v) x := by
  unfold GPR.get storeCell
  rw [read_put_other _ _ _ _ r.pc_ne.symm]
  exact prepare_get h

theorem liveCell (e : Entry c p s saved) (live : Live c p s t i)
    (hk : k < c.input.peers.length) (v : Peer)
    (next : (siteAt i).offset + (siteAt i).encoding.width = (siteAt j).offset) :
    Live c p s (storeCell c p i t k v) j := by
  refine ⟨stable_put (stableCell (stable_put live.stable .nextPC _ rfl) _ _ (e.cellOrdinary k hk)) .PC _ rfl,
    ?_,(read_put _ _ _).trans (congrArg some (pc_next _ _ _ next))⟩
  intro n hn
  have span : (wrapCode c).Contains (c.base + N n) :=
    VarintLength.RISCV64.region_contains_offset _ (e.valid _ (by simp [regions])) n (by
      change n < 200 at hn;change n < 202;omega)
  have sep := ApartCell e (by simp [regions])
    (fun eq => (by decide : 202 ≠ 262144) (congrArg Region.size eq)) span hk
  rw [← live.image n hn]
  change ((patchU32 t (p.physical (c.cell k)) v).mem[(p.physical (c.base + N n)).toNat]?).getD 0 = _
  rw [patchU32_outside _ _ _ _ sep];rfl

theorem swapData (e : Entry c p s saved) (h : Data c p s saved ps t)
    (hk : k < c.input.peers.length) (hl : l < c.input.peers.length)
    {x y : Peer} (xi : ps[k]? = some x) (yj : ps[l]? = some y) :
    Data c p s saved (exchange ps (l,k)) (storeCell c p 63 (storeCell c p 62 t l x) k y) := by
  let m := patchU32 (patchU32 t (p.physical (c.cell l)) x) (p.physical (c.cell k)) y
  have data : Data c p s saved (exchange ps (l,k)) m := by
    have len := h.perm.length_eq
    refine ⟨(h.outside.set hl x).set hk y,(h.regs.set e hl x).set e hk y,?_,(exchange_perm _ _).trans h.perm⟩
    simp only [exchange,yj,xi]
    exact (h.contents.set e hl x len).set e hk y (by simp [len])
  exact data.same rfl

end Libp2p.KeepOutbound.RISCV64
