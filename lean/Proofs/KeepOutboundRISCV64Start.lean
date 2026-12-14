import Proofs.KeepOutboundRISCV64Entry
import Proofs.KeepOutboundRISCV64Invoke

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


def entryTrace (c : Call) :=
  (([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18] ++ clampPath c ++ [21,22]).map (eventAt c))

theorem start (e : Entry c p s saved) :
    ∃ t, Prefix c p s (entryTrace c) t ∧ Inv c p s saved ⟨.count,c.input.peers,0,0,0⟩ t := by
  obtain ⟨a,ra,h⟩ := save e
  obtain ⟨b,rb,lb,hb⟩ := configure e h
  obtain ⟨v,rv,lv,hv⟩ := clamp e hb lb
  have a21 := closed_zero e lv .x20 rfl rfl
  let z := advance c.base 21 v .x20 0
  have l22 : Live c p s z 22 := live_advance lv _ _ rfl
  have a22 := closed_zero e l22 .x21 rfl rfl
  rw [entryTrace,List.map_append,List.map_append]
  exact ⟨_,((ra.append rb).append rv).append (.next a21 (.next a22 (.nil _))),
    ⟨hv.data.same rfl,(advance_keeps (by decide) (advance_keeps (by decide) hv.sp)),
     (advance_keeps (by decide) (advance_keeps (by decide) hv.array)),
     (advance_keeps (by decide) (advance_keeps (by decide) hv.held)),
     (advance_keeps (by decide) (advance_keeps (by decide) hv.size)),
     advance_keeps (by decide) (advance_get _ _ _ _ _),advance_get _ _ _ _ _,fun h => (h rfl).elim,
     (advance_keeps (by decide) (advance_keeps (by decide) hv.quota)),
     (advance_keeps (by decide) (advance_keeps (by decide) hv.node))⟩,
    live_advance l22 _ _ rfl⟩

variable {n x y : Nat}

theorem toSearch (e : Entry c p s saved)
    (h : Body c p s saved ⟨.count,c.input.peers,prefixSize c.input,0,n⟩ t) (live : Live c p s t 23) :
    ∃ u, Prefix c p t ([23,34,35].map (eventAt c)) u ∧
      Inv c p s saved ⟨.forward,c.input.peers,prefixSize c.input,prefixSize c.input,n⟩ u := by
  obtain ⟨v,f⟩ := bgeu e live 34 24 26 .x21 .x18 rfl rfl rfl rfl h.forward h.held
  change Flow c p s t v 23 (if (N (prefixSize c.input)).toNat ≤ (N (prefixSize c.input)).toNat then 34 else 24) at f
  rw [if_pos (Nat.le_refl _)] at f
  have hv := h.flow f
  let a := advance c.base 34 v .x21 (N (prefixSize c.input))
  have a34 := closed_move e f.live .x18 .x21 rfl hv.held rfl
  have l35 : Live c p s a 35 := live_advance f.live _ _ rfl
  have a35 := closed_move e l35 .x18 .x22 rfl (advance_keeps (by decide) hv.held) rfl
  exact ⟨_,.next f.step (.next a34 (.next a35 (.nil _))),
    ⟨hv.data.same rfl,(advance_keeps (by decide) (advance_keeps (by decide) hv.sp)),
     (advance_keeps (by decide) (advance_keeps (by decide) hv.array)),
     (advance_keeps (by decide) (advance_keeps (by decide) hv.held)),
     (advance_keeps (by decide) (advance_keeps (by decide) hv.size)),
     (advance_keeps (by decide) (advance_keeps (by decide) hv.total)),
     advance_keeps (by decide) (advance_get _ _ _ _ _),fun _ => advance_get _ _ _ _ _,
     (advance_keeps (by decide) (advance_keeps (by decide) hv.quota)),
     (advance_keeps (by decide) (advance_keeps (by decide) hv.node))⟩,
    live_advance l35 _ _ rfl⟩

end Libp2p.KeepOutbound.RISCV64
