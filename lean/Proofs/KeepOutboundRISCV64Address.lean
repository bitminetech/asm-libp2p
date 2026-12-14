import Proofs.KeepOutboundRISCV64Count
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


variable {x y n : Nat} {ps : List Peer} {bit : Bool}

theorem closed_shift (e : Entry c p s saved) (live : Live c p s t i) (src dst : GPR)
    (shape : (siteAt i).scalar = .SHIFTIOP (2,.Regidx src.idx,.Regidx dst.idx,.SLLI))
    (silent : (eventAt c i).data = none) (val : src.get t (N x)) :
    ClosedStep c p i t (advance c.base i t dst (N (4 * x))) := by
  have scale : (N x <<< (2 : Nat)) = N (4 * x) := by
    rw [BitVec.shiftLeft_eq_mul_twoPow,N,N,BitVec.ofNat_mul,BitVec.mul_comm]
    rfl
  apply closed_register e live dst _
  · intro writes _
    rw [shape]
    exact execute_slli2 _ _ _ _ _ (GPR.read (prepare_get (peer_get val writes)))
      (by rw [scale];exact dst.write _ _)
  · intro writes
    unfold observed
    rw [shape]
    exact (show (⟨(eventAt c i).pc,(eventAt c i).granules,none⟩ : Observation) = eventAt c i from
      by rw [← silent])

theorem addresses (e : Entry c p s saved)
    (h : Body c p s saved ⟨.reverse,ps,x,y,n⟩ t) (l56 : Live c p s t 56) :
    ∃ u, Prefix c p t ([56,57,58,59].map (eventAt c)) u ∧ Live c p s u 60 ∧
      Body c p s saved ⟨.reverse,ps,x,y,n⟩ u ∧ GPR.x5.get u (c.cell x) ∧ GPR.x6.get u (c.cell y) := by
  let t56 := t
  have h56 := h
  let t57 := advance c.base 56 t56 .x5 (N (4 * x))
  have a56 : ClosedStep c p 56 t56 t57 :=
    closed_shift e l56 .x21 .x5 rfl rfl h56.forward
  have h57 := h56.temp 56 .x5 (N (4 * x)) (by decide)
  have l57 : Live c p s t57 57 := live_advance l56 _ _ rfl
  let t58 := advance c.base 57 t57 .x5 (c.cell x)
  have a57 : ClosedStep c p 57 t57 t58 :=
    closed_add e l57 .x5 .x9 .x5 rfl rfl (advance_get _ _ _ _ _) h57.array (BitVec.add_comm _ _)
  have h58 := h57.temp 57 .x5 (c.cell x) (by decide)
  have l58 : Live c p s t58 58 := live_advance l57 _ _ rfl
  let t59 := advance c.base 58 t58 .x6 (N (4 * y))
  have a58 : ClosedStep c p 58 t58 t59 :=
    closed_shift e l58 .x22 .x6 rfl rfl (h58.reverse (by intro bad;cases bad))
  have h59 := h58.temp 58 .x6 (N (4 * y)) (by decide)
  have l59 : Live c p s t59 59 := live_advance l58 _ _ rfl
  let t60 := advance c.base 59 t59 .x6 (c.cell y)
  have a59 : ClosedStep c p 59 t59 t60 :=
    closed_add e l59 .x6 .x9 .x6 rfl rfl (advance_get _ _ _ _ _) h59.array (BitVec.add_comm _ _)
  have h60 := h59.temp 59 .x6 (c.cell y) (by decide)
  have l60 : Live c p s t60 60 := live_advance l59 _ _ rfl
  exact ⟨t60,(.next a56 (.next a57 (.next a58 (.next a59 (.nil _))))),l60,h60,
    (advance_keeps (by decide) (advance_keeps (by decide) (advance_get _ _ _ _ _))),advance_get _ _ _ _ _⟩

end Libp2p.KeepOutbound.RISCV64
