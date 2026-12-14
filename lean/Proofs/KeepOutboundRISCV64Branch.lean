import Proofs.KeepOutboundRISCV64Control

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


theorem bltu (e : Entry c p s saved) (live : Live c p s t i)
    (target next : Fin 83) (disp : BitVec 13) (l r : GPR)
    (shape : (siteAt i).scalar = .BTYPE (disp,.Regidx r.idx,.Regidx l.idx,.BLTU))
    (seq : (siteAt i).offset + (siteAt i).encoding.width = (siteAt next).offset)
    (dest : (BitVec.ofNat 64 (siteAt i).offset + sign_extend (m:=64) disp) =
      BitVec.ofNat 64 (siteAt target).offset) (silent : (eventAt c i).data = none)
    {x y : Address} (left : l.get t x) (right : r.get t y) :
    ∃ u, Flow c p s t u i (if x.toNat < y.toNat then target else next) := by
  apply control e live target next _ seq
  · intro w
    unfold observed
    rw [shape]
    exact (show (⟨(eventAt c i).pc,(eventAt c i).granules,none⟩ : Observation) = eventAt c i from
      by rw [← silent])
  · intro w safe
    let m := prepare c.base i (applyPeerWrites t w)
    have here := live_peers live w safe
    have pc : m.regs.get? .PC = some (sitePC c.base i) :=
      (read_put_other _ _ _ _ (by decide)).trans here.pc
    have atTarget : sitePC c.base i + sign_extend (m:=64) disp = sitePC c.base target := by
      rw [sitePC,BitVec.add_assoc,dest];rfl
    rw [shape]
    exact execute_bltu m _ x y _ _ disp _ pc
      (GPR.read (prepare_get (peer_get left w))) (GPR.read (prepare_get (peer_get right w)))
      atTarget (site_even e _) (e.profile m (stable_put here.stable .nextPC _ rfl)).1

theorem bgeu (e : Entry c p s saved) (live : Live c p s t i)
    (target next : Fin 83) (disp : BitVec 13) (l r : GPR)
    (shape : (siteAt i).scalar = .BTYPE (disp,.Regidx r.idx,.Regidx l.idx,.BGEU))
    (seq : (siteAt i).offset + (siteAt i).encoding.width = (siteAt next).offset)
    (dest : (BitVec.ofNat 64 (siteAt i).offset + sign_extend (m:=64) disp) =
      BitVec.ofNat 64 (siteAt target).offset) (silent : (eventAt c i).data = none)
    {x y : Address} (left : l.get t x) (right : r.get t y) :
    ∃ u, Flow c p s t u i (if y.toNat ≤ x.toNat then target else next) := by
  apply control e live target next _ seq
  · intro w
    unfold observed
    rw [shape]
    exact (show (⟨(eventAt c i).pc,(eventAt c i).granules,none⟩ : Observation) = eventAt c i from
      by rw [← silent])
  · intro w safe
    let m := prepare c.base i (applyPeerWrites t w)
    have here := live_peers live w safe
    have pc : m.regs.get? .PC = some (sitePC c.base i) :=
      (read_put_other _ _ _ _ (by decide)).trans here.pc
    have atTarget : sitePC c.base i + sign_extend (m:=64) disp = sitePC c.base target := by
      rw [sitePC,BitVec.add_assoc,dest];rfl
    rw [shape]
    exact execute_bgeu m _ x y _ _ disp _ pc
      (GPR.read (prepare_get (peer_get left w))) (GPR.read (prepare_get (peer_get right w)))
      atTarget (site_even e _) (e.profile m (stable_put here.stable .nextPC _ rfl)).1

theorem beq (e : Entry c p s saved) (live : Live c p s t i)
    (target next : Fin 83) (disp : BitVec 13) (l : GPR)
    (shape : (siteAt i).scalar = .BTYPE (disp,.Regidx 0,.Regidx l.idx,.BEQ))
    (seq : (siteAt i).offset + (siteAt i).encoding.width = (siteAt next).offset)
    (dest : (BitVec.ofNat 64 (siteAt i).offset + sign_extend (m:=64) disp) =
      BitVec.ofNat 64 (siteAt target).offset) (silent : (eventAt c i).data = none)
    {x : Address} (left : l.get t x) :
    ∃ u, Flow c p s t u i (if x = 0 then target else next) := by
  apply control e live target next _ seq
  · intro w
    unfold observed
    rw [shape]
    exact (show (⟨(eventAt c i).pc,(eventAt c i).granules,none⟩ : Observation) = eventAt c i from
      by rw [← silent])
  · intro w safe
    let m := prepare c.base i (applyPeerWrites t w)
    have here := live_peers live w safe
    have pc : m.regs.get? .PC = some (sitePC c.base i) :=
      (read_put_other _ _ _ _ (by decide)).trans here.pc
    have atTarget : sitePC c.base i + sign_extend (m:=64) disp = sitePC c.base target := by
      rw [sitePC,BitVec.add_assoc,dest];rfl
    rw [shape]
    exact execute_beq m _ x 0 _ _ disp _ pc
      (GPR.read (prepare_get (peer_get left w))) (zero_read m)
      atTarget (site_even e _) (e.profile m (stable_put here.stable .nextPC _ rfl)).1

theorem bne (e : Entry c p s saved) (live : Live c p s t i)
    (target next : Fin 83) (disp : BitVec 13) (l : GPR)
    (shape : (siteAt i).scalar = .BTYPE (disp,.Regidx 0,.Regidx l.idx,.BNE))
    (seq : (siteAt i).offset + (siteAt i).encoding.width = (siteAt next).offset)
    (dest : (BitVec.ofNat 64 (siteAt i).offset + sign_extend (m:=64) disp) =
      BitVec.ofNat 64 (siteAt target).offset) (silent : (eventAt c i).data = none)
    {x : Address} (left : l.get t x) :
    ∃ u, Flow c p s t u i (if x ≠ 0 then target else next) := by
  apply control e live target next _ seq
  · intro w
    unfold observed
    rw [shape]
    exact (show (⟨(eventAt c i).pc,(eventAt c i).granules,none⟩ : Observation) = eventAt c i from
      by rw [← silent])
  · intro w safe
    let m := prepare c.base i (applyPeerWrites t w)
    have here := live_peers live w safe
    have pc : m.regs.get? .PC = some (sitePC c.base i) :=
      (read_put_other _ _ _ _ (by decide)).trans here.pc
    have atTarget : sitePC c.base i + sign_extend (m:=64) disp = sitePC c.base target := by
      rw [sitePC,BitVec.add_assoc,dest];rfl
    rw [shape]
    exact execute_bne m _ x 0 _ _ disp _ pc
      (GPR.read (prepare_get (peer_get left w))) (zero_read m)
      atTarget (site_even e _) (e.profile m (stable_put here.stable .nextPC _ rfl)).1

end Libp2p.KeepOutbound.RISCV64
