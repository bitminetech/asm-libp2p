import Proofs.KeepOutboundRISCV64Regions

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


structure Config (c : Call) (p : Mapping) (s : Machine) (saved : Fin 13 → Address)
    (t : Machine) (k : Nat) : Prop where
  data : Data c p s saved c.input.peers t
  sp : GPR.x2.get t c.frame
  array : GPR.x9.get t c.array
  held : GPR.x18.get t (N k)
  size : GPR.x19.get t (N c.input.peers.length)
  quota : GPR.x23.get t (N c.input.quota)
  node : GPR.x24.get t c.state

theorem configure (e : Entry c p s saved) (h : Saving c p s t saved 13) :
    ∃ u, Prefix c p t ([14,15,16,17,18].map (eventAt c)) u ∧ Live c p s u 19 ∧
      Config c p s saved u c.input.kept := by
  have mem := h.mem
  rw [spillAll] at mem
  have data := (savedData e).same mem
  have span (x : Nat) (hx : x ≤ 16) : Span (limitsRegion c) (c.limits + N x) 8 :=
    bytes_span (e.valid _ (by simp [regions])) x 8 (by change x+8 ≤ 24;omega)
  have aligned (x : Nat) (hx : x % 8 = 0) : (c.limits + N x).toNat % 8 = 0 := by
    simp only [N,BitVec.toNat_add,BitVec.toNat_ofNat]
    simp [Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64),Nat.add_mod,e.limitsAligned,hx]
  have first : Span (limitsRegion c) c.limits 8 := by simpa [N] using span 0 (by decide)
  have v0 := (data.outside.limit e first).trans (N_eq e.held)
  have v1 := (data.outside.limit e (span 8 (by decide))).trans (N_eq e.size)
  have v2 := (data.outside.limit e (span 16 (by decide))).trans (N_eq e.quota)
  let t14 := t
  have l14 : Live c p s t14 14 := h.atPC
  let t15 := advance c.base 14 t14 .x9 c.array
  have a14 : ClosedStep c p 14 t14 t15 :=
    closed_move e l14 .x10 .x9 rfl h.array rfl
  have l15 : Live c p s t15 15 := live_advance l14 _ _ rfl
  let t16 := advance c.base 15 t15 .x24 c.state
  have a15 : ClosedStep c p 15 t15 t16 :=
    closed_move e l15 .x12 .x24 rfl (advance_keeps (by decide) h.state) rfl
  have l16 : Live c p s t16 16 := live_advance l15 _ _ rfl
  let t17 := advance c.base 16 t16 .x18 (N c.input.kept)
  have a16 : ClosedStep c p 16 t16 t17 :=
    closed_load e l16 .x11 .x18 0 rfl (advance_keeps (by decide) (advance_keeps (by decide) h.limits)) (by exact BitVec.add_zero _)
      (.inr (.inr (.inl first))) e.limitsAligned v0 rfl
  have l17 : Live c p s t17 17 := live_advance l16 _ _ rfl
  let t18 := advance c.base 17 t17 .x19 (N c.input.peers.length)
  have a17 : ClosedStep c p 17 t17 t18 :=
    closed_load e l17 .x11 .x19 8 rfl (advance_keeps (by decide) (advance_keeps (by decide) (advance_keeps (by decide) h.limits))) rfl
      (.inr (.inr (.inl (span 8 (by decide))))) (aligned 8 (by decide)) v1 rfl
  have l18 : Live c p s t18 18 := live_advance l17 _ _ rfl
  let t19 := advance c.base 18 t18 .x23 (N c.input.quota)
  have a18 : ClosedStep c p 18 t18 t19 :=
    closed_load e l18 .x11 .x23 16 rfl (advance_keeps (by decide) (advance_keeps (by decide) (advance_keeps (by decide) (advance_keeps (by decide) h.limits)))) rfl
      (.inr (.inr (.inl (span 16 (by decide))))) (aligned 16 (by decide)) v2 rfl
  have l19 : Live c p s t19 19 := live_advance l18 _ _ rfl
  exact ⟨t19,(.next a14 (.next a15 (.next a16 (.next a17 (.next a18 (.nil _)))))),l19,data.same rfl,
    (advance_keeps (by decide) (advance_keeps (by decide) (advance_keeps (by decide) (advance_keeps (by decide) (advance_keeps (by decide) h.sp))))),
    (advance_keeps (by decide) (advance_keeps (by decide) (advance_keeps (by decide) (advance_keeps (by decide) (advance_get _ _ _ _ _))))),
    (advance_keeps (by decide) (advance_keeps (by decide) (advance_get _ _ _ _ _))),
    (advance_keeps (by decide) (advance_get _ _ _ _ _)),
    (advance_get _ _ _ _ _),
    (advance_keeps (by decide) (advance_keeps (by decide) (advance_keeps (by decide) (advance_get _ _ _ _ _))))⟩

def clampPath (c : Call) : List (Fin 83) :=
  if c.input.kept < c.input.peers.length then [19] else [19,20]

theorem clamp (e : Entry c p s saved) (h : Config c p s saved t c.input.kept)
    (live : Live c p s t 19) :
    ∃ u, Prefix c p t ((clampPath c).map (eventAt c)) u ∧ Live c p s u 21 ∧
      Config c p s saved u (prefixSize c.input) := by
  obtain ⟨v,f⟩ := bltu e live 21 20 6 .x18 .x19 rfl rfl rfl rfl h.held h.size
  have small := e.small
  rw [N_val e.heldBound,N_val (by omega)] at f
  unfold clampPath prefixSize
  split
  · rename_i lt
    rw [if_pos lt] at f
    rw [Nat.min_eq_left (Nat.le_of_lt lt)]
    exact ⟨v,.next f.step (.nil _),f.live,h.data.same f.mem,f.regs h.sp,f.regs h.array,
      f.regs h.held,f.regs h.size,f.regs h.quota,f.regs h.node⟩
  · rename_i ge
    rw [if_neg ge] at f
    rw [Nat.min_eq_right (by omega)]
    have a := closed_move e f.live .x19 .x18 rfl (f.regs h.size) rfl
    exact ⟨_,.next f.step (.next a (.nil _)),live_advance f.live _ _ rfl,
      (h.data.same f.mem).same rfl,advance_keeps (by decide) (f.regs h.sp),
      advance_keeps (by decide) (f.regs h.array),advance_get _ _ _ _ _,
      advance_keeps (by decide) (f.regs h.size),advance_keeps (by decide) (f.regs h.quota),
      advance_keeps (by decide) (f.regs h.node)⟩

end Libp2p.KeepOutbound.RISCV64
