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


variable {x y : Nat} {bit : Bool}

theorem closed_add (e : Entry c p s saved) (h : Live c p s t i) (l r dst : GPR)
    (shape : (siteAt i).scalar = .RTYPE (.Regidx r.idx,.Regidx l.idx,.Regidx dst.idx,.ADD))
    (silent : (eventAt c i).data = none)
    {a b v : Address} (ha : l.get t a) (hb : r.get t b) (sum : a+b = v) :
    ClosedStep c p i t (advance c.base i t dst v) := by
  apply closed_register e h dst v
  · intro w _
    rw [shape]
    exact ShellSize.RISCV64.execute_add _ _ _ _ a b _
      (GPR.read (prepare_get (peer_get ha w))) (GPR.read (prepare_get (peer_get hb w)))
      (by rw [sum];exact dst.write _ _)
  · intro writes
    unfold observed
    rw [shape]
    exact (show (⟨(eventAt c i).pc,(eventAt c i).granules,none⟩ : Observation) = eventAt c i from
      by rw [← silent])

def countTrace (c : Call) (x : Nat) :=
  [eventAt c 23] ++ invokeTrace c 0 c.input.peers x ++ [31,32,33].map (eventAt c)

theorem counted (e : Entry c p s saved)
    (h : Body c p s saved ⟨.count,c.input.peers,x,0,y⟩ t) (live : Live c p s t 23)
    (inside : x < prefixSize c.input) (known : Classified c.input.outbound c.input.peers x bit) :
    ∃ u, Prefix c p t (countTrace c x) u ∧ Inv c p s saved ⟨.count,c.input.peers,x+1,0,y+bit.toNat⟩ u := by
  have small := e.prefixBound
  obtain ⟨v,f⟩ := bgeu e live 34 24 26 .x21 .x18 rfl rfl rfl rfl h.forward h.held
  dsimp only at f
  rw [N_val (by omega),N_val (by omega),if_neg (Nat.not_le.mpr inside)] at f
  have hv := h.flow f
  obtain ⟨m,r,g,l,flag⟩ := invoke e hv 0 f.live hv.forward known
  let a := advance c.base 31 m .x20 (N (y+bit.toNat))
  have a31 : ClosedStep c p 31 m a :=
    closed_add e l .x20 .x10 .x20 rfl rfl g.total flag (by cases bit <;> exact N_add _ _)
  have l32 : Live c p s a 32 := live_advance l _ _ rfl
  let b := advance c.base 32 a .x21 (N (x+1))
  have a32 : ClosedStep c p 32 a b :=
    closed_addi e l32 .x21 .x21 1 rfl (advance_keeps (by decide) g.forward) (N_inc x) rfl
  have l33 : Live c p s b 33 := live_advance l32 _ _ rfl
  obtain ⟨u,z⟩ := rewind e l33 23 34 2097128 rfl rfl rfl rfl
  have final : Body c p s saved ⟨.count,c.input.peers,x+1,0,y+bit.toNat⟩ b :=
    ⟨g.data.same rfl,(advance_keeps (by decide) (advance_keeps (by decide) g.sp)),
     (advance_keeps (by decide) (advance_keeps (by decide) g.array)),
     (advance_keeps (by decide) (advance_keeps (by decide) g.held)),
     (advance_keeps (by decide) (advance_keeps (by decide) g.size)),
     advance_keeps (by decide) (advance_get _ _ _ _ _),advance_get _ _ _ _ _,fun h => (h rfl).elim,
     (advance_keeps (by decide) (advance_keeps (by decide) g.quota)),
     (advance_keeps (by decide) (advance_keeps (by decide) g.node))⟩
  exact ⟨u,(Prefix.next f.step r).append (.next a31 (.next a32 (.next z.step (.nil _)))),final.flow z,z.live⟩

end Libp2p.KeepOutbound.RISCV64
