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

theorem reverseGuard (e : Entry c p s saved) (h : Body c p s saved ⟨.reverse,ps,x,y,n⟩ t)
    (live : Live c p s t 46) (le : y ≤ prefixSize c.input) :
    ∃ u, Flow c p s t u 46 (if y = 0 then 67 else 47) := by
  have small := e.prefixBound
  obtain ⟨v,f⟩ := beq e live 67 47 58 .x22 rfl rfl rfl rfl (h.reverse (by intro bad; cases bad))
  have eq : N y = 0 ↔ y = 0 := by
    constructor
    · intro a
      have b := N_val (x:=y) (by omega)
      rw [a] at b
      exact b.symm
    · rintro rfl;rfl
  dsimp only at f
  refine ⟨v,?_⟩
  simpa only [eq] using f

def leftTrace (c : Call) (ps : List Peer) (y : Nat) :=
  [eventAt c 46,eventAt c 47] ++ invokeTrace c 2 ps y ++ [eventAt c 55]

theorem scanLeft (e : Entry c p s saved) (h : Body c p s saved ⟨.reverse,ps,x,y+1,n⟩ t)
    (live : Live c p s t 46) (le : y+1 ≤ prefixSize c.input) (known : Classified c.input.outbound ps y bit) :
    ∃ u, Prefix c p t (leftTrace c ps y) u ∧ Body c p s saved ⟨.reverse,ps,x,y,n⟩ u ∧
      Live c p s u (if bit then 46 else 56) := by
  obtain ⟨v,f⟩ := reverseGuard e h live le
  rw [if_neg (by omega)] at f
  have b := h.flow f
  let w := advance c.base 47 v .x22 (N y)
  have diff : N (y+1) + (-1#12).signExtend 64 = N y := by
    rw [← N_add];change N y + 1 + (-1#64) = N y; bv_omega
  have a47 : ClosedStep c p 47 v w :=
    closed_addi e f.live .x22 .x22 (-1) rfl (b.reverse (by intro bad; cases bad)) diff rfl
  have l48 : Live c p s w 48 := live_advance f.live _ _ rfl
  have hw : Body c p s saved ⟨.reverse,ps,x,y,n⟩ w :=
    ⟨b.data.same rfl,advance_keeps (by decide) b.sp,
     advance_keeps (by decide) b.array,
     advance_keeps (by decide) b.held,
     advance_keeps (by decide) b.size,
     advance_keeps (by decide) b.total,
     advance_keeps (by decide) b.forward,
     fun _ => advance_get _ _ _ _ _,advance_keeps (by decide) b.quota,advance_keeps (by decide) b.node⟩
  obtain ⟨m,r,hm,l,flag⟩ := invoke e hw 2 l48 (hw.reverse (by intro bad; cases bad)) known
  obtain ⟨u,z⟩ := bne e l 46 56 8170 .x10 rfl rfl rfl rfl flag
  rw [show (if ListOutbound.outcome bit ≠ 0 then (46 : Fin 83) else 56) =
    (if bit then 46 else 56) from by cases bit <;> rfl] at z
  exact ⟨u,(Prefix.next f.step (.next a47 r)).append (.next z.step (.nil _)),hm.flow z,z.live⟩

end Libp2p.KeepOutbound.RISCV64
