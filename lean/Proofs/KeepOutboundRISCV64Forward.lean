import Proofs.KeepOutboundRISCV64Count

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

theorem quotaGuard (e : Entry c p s saved) (h : Body c p s saved ⟨.forward,ps,x,y,n⟩ t)
    (live : Live c p s t 36) (le : n ≤ prefixSize c.input) :
    ∃ u, Flow c p s t u 36 (if c.input.quota ≤ n then 67 else 37) := by
  have small := e.prefixBound
  obtain ⟨v,f⟩ := bgeu e live 67 37 84 .x20 .x23 rfl rfl rfl rfl h.total h.quota
  dsimp only at f
  rw [N_val e.quotaBound,N_val (by omega)] at f
  exact ⟨v,f⟩

theorem sizeGuard (e : Entry c p s saved) (h : Body c p s saved ⟨.forward,ps,x,y,n⟩ t)
    (live : Live c p s t 37) (le : x ≤ c.input.peers.length) :
    ∃ u, Flow c p s t u 37 (if c.input.peers.length ≤ x then 67 else 38) := by
  have small := e.small
  obtain ⟨v,f⟩ := bgeu e live 67 38 80 .x21 .x19 rfl rfl rfl rfl h.forward h.size
  dsimp only at f
  rw [N_val (by omega),N_val (by omega)] at f
  exact ⟨v,f⟩

def rightTrace (c : Call) (ps : List Peer) (x : Nat) :=
  [eventAt c 36,eventAt c 37] ++ invokeTrace c 1 ps x ++ [eventAt c 45]

theorem scanRight (e : Entry c p s saved) (h : Body c p s saved ⟨.forward,ps,x,y,n⟩ t)
    (live : Live c p s t 36) (le : n ≤ prefixSize c.input) (need : n < c.input.quota)
    (inside : x < c.input.peers.length) (known : Classified c.input.outbound ps x bit) :
    ∃ u, Prefix c p t (rightTrace c ps x) u ∧ Body c p s saved ⟨.forward,ps,x,y,n⟩ u ∧
      Live c p s u (if bit then 46 else 65) := by
  obtain ⟨v,f⟩ := quotaGuard e h live le
  rw [if_neg (Nat.not_le.mpr need)] at f
  obtain ⟨w,g⟩ := sizeGuard e (h.flow f) f.live (Nat.le_of_lt inside)
  rw [if_neg (Nat.not_le.mpr inside)] at g
  have hw := (h.flow f).flow g
  obtain ⟨m,r,b,l,flag⟩ := invoke e hw 1 g.live hw.forward known
  obtain ⟨u,z⟩ := beq e l 65 46 56 .x10 rfl rfl rfl rfl flag
  rw [show (if ListOutbound.outcome bit = 0 then (65 : Fin 83) else 46) =
    (if bit then 46 else 65) from by cases bit <;> rfl] at z
  exact ⟨u,(Prefix.next f.step (.next g.step r)).append (.next z.step (.nil _)),b.flow z,z.live⟩

theorem becomeReverse (h : Body c p s saved ⟨.forward,ps,x,y,n⟩ t) :
    Body c p s saved ⟨.reverse,ps,x,y,n⟩ t :=
  ⟨h.data,h.sp,h.array,h.held,h.size,h.total,h.forward,fun _ => h.reverse (by intro bad; cases bad),h.quota,h.node⟩

theorem skipToHead (e : Entry c p s saved) (h : Body c p s saved ⟨.forward,ps,x,y,n⟩ t)
    (live : Live c p s t 65) :
    ∃ u, Prefix c p t [eventAt c 65,eventAt c 66] u ∧ Inv c p s saved ⟨.forward,ps,x+1,y,n⟩ u := by
  let m := advance c.base 65 t .x21 (N (x+1))
  have a65 : ClosedStep c p 65 t m := closed_addi e live .x21 .x21 1 rfl h.forward (N_inc x) rfl
  have l : Live c p s m 66 := live_advance live _ _ rfl
  have b : Body c p s saved ⟨.forward,ps,x+1,y,n⟩ m :=
    ⟨h.data.same rfl,advance_keeps (by decide) h.sp,
     advance_keeps (by decide) h.array,
     advance_keeps (by decide) h.held,
     advance_keeps (by decide) h.size,
     advance_keeps (by decide) h.total,
     advance_get _ _ _ _ _,fun ph => advance_keeps (by decide) (h.reverse ph),
     advance_keeps (by decide) h.quota,advance_keeps (by decide) h.node⟩
  obtain ⟨u,f⟩ := rewind e l 36 67 2097070 rfl rfl rfl rfl
  exact ⟨u,.next a65 (.next f.step (.nil _)),b.flow f,f.live⟩

end Libp2p.KeepOutbound.RISCV64
