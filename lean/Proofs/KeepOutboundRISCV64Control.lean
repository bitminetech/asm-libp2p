import Proofs.KeepOutboundRISCV64Return
import Proofs.KeepOutboundRISCV64BranchOps
import Proofs.KeepOutboundRISCV64Move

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


structure Flow (c : Call) (p : Mapping) (s t u : Machine) (i j : Fin 83) : Prop where
  step : ClosedStep c p i t u
  live : Live c p s u j
  regs : ∀ {r : GPR} {x : Address}, r.get t x → r.get u x
  mem : u.mem = t.mem

theorem site_even (e : Entry c p s saved) (k : Fin 83) :
    Sail.BitVec.access (sitePC c.base k) 0 = 0#1 := by
  exact VarintLength.RISCV64.aligned_offset c.base e.codeEven _
    (site_bounds (show siteAt k ∈ sites from List.getElem_mem k.isLt)).2.1

theorem control (e : Entry c p s saved) (live : Live c p s t i)
    (target next : Fin 83) (cond : Prop) [Decidable cond]
    (seq : (siteAt i).offset + (siteAt i).encoding.width = (siteAt next).offset)
    (silent : ∀ w, observed c.base i (applyPeerWrites t w) = eventAt c i)
    (handler : ∀ w, (∀ x ∈ w, PeerSafe c p x.1) →
      let m := prepare c.base i (applyPeerWrites t w)
      (executeScalar (siteAt i).scalar).run m =
        .ok (.Retire_Success ()) (if cond then put m .nextPC (sitePC c.base target) else m)) :
    ∃ u, Flow c p s t u i (if cond then target else next) := by
  by_cases yes : cond
  · rw [if_pos yes]
    refine ⟨taken c.base i t (sitePC c.base target),?_,
      ⟨stable_put (stable_put (stable_put live.stable .nextPC _ rfl) .nextPC _ rfl) .PC _ rfl,
       live.image,read_put _ _ _⟩,fun h => taken_get h,rfl⟩
    intro w safe
    have ready := live_peers live w safe
    have eff := handler w safe
    simp only [if_pos yes] at eff
    have step := (context e ready.stable ready.image i ready.pc).retire eff _ (read_put _ _ _)
    simpa only [taken,prepare,put_peers] using one e ready step (silent w)
  · rw [if_neg yes]
    refine ⟨fall c.base i t,?_,⟨stable_put (stable_put live.stable .nextPC _ rfl) .PC _ rfl,
      live.image,(read_put _ _ _).trans (congrArg some (pc_next _ _ _ seq))⟩,?_,rfl⟩
    · intro w safe
      have ready := live_peers live w safe
      have eff := handler w safe
      simp only [if_neg yes] at eff
      have step := (context e ready.stable ready.image i ready.pc).retire eff
        (sequential c.base i) (read_put _ _ _)
      simpa only [fall,prepare,put_peers] using one e ready step (silent w)
    · intro r x h
      unfold GPR.get fall
      rw [read_put_other _ _ _ _ r.pc_ne.symm]
      exact prepare_get h

theorem rewind (e : Entry c p s saved) (live : Live c p s t i)
    (target next : Fin 83) (disp : BitVec 21)
    (shape : (siteAt i).scalar = .JAL (disp,.Regidx 0))
    (seq : (siteAt i).offset + (siteAt i).encoding.width = (siteAt next).offset)
    (dest : (BitVec.ofNat 64 (siteAt i).offset + sign_extend (m:=64) disp) =
      BitVec.ofNat 64 (siteAt target).offset) (silent : (eventAt c i).data = none) :
    ∃ u, Flow c p s t u i target := by
  apply control e live target next True seq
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
    have edge := execute_unlinked_jump m _ (sequential c.base i) disp pc (read_put _ _ _)
      (by rw [atTarget];exact site_even e _) (e.profile m (stable_put here.stable .nextPC _ rfl)).1
    rw [atTarget] at edge
    rw [shape]
    exact edge

end Libp2p.KeepOutbound.RISCV64
