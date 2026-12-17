import Proofs.ShellClockRISCV64Control
namespace Libp2p.ShellClock.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers patchWord)
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

variable {p : Placement} {s t v : Machine} {base state stop : Address} {q : Samples}

open Libp2p.ShellAddress.RISCV64 (aligned_at)

theorem go2 (b : Boundary p s base state stop) (live : Live p s base t 21)
    (ptr : t.regs.get? .x16 = some state)
    (val8 : mappedBytes (p.view t) (state+8) 8 = q.realtime) :
    ∃ u, Prefix p base stop state t
      [event base 21 (some ((state+8#64),8)),event base 22 (some ((state+48#64),8)),event base 23,event base 24,event base 25,event base 26] u ∧
      Live p s base u 27 ∧ arguments state u 27 ∧ u.regs.get? .x16 = some state ∧
      u.mem = (store p t (state+48) q.realtime).mem := by
  let m21 := t
  have l21 : Live p s base m21 21 := live
  have r21_16 : m21.regs.get? .x16 = some (state) := by
    simp (disch := decide) only [m21,stored,patch_regs,writeAdvanced,finishAt,prepared,
      read_put,read_put_other,ptr]
  have h21 := field_prefix b l21.stable l21.image 21 l21.pc
    (ptr := state) (address := state + 8#64) (.Regidx 13) (.Regidx 16) 8 rfl rfl
    (loan := Borrowed.low) (aligned_at state 8 8 (Or.inr (Or.inr rfl)) b.stateAligned (by decide)
      (by have span : state.toNat + 56 ≤ 2^64 := b.stateExtent; omega))
    (fun u regs => reg16 u _ (prep_read r21_16 regs (by decide))) .x13 rfl (by decide) put13
  have v21 : mappedBytes (p.view m21) (state+8#64) 8 = q.realtime := val8
  rw [v21, observe21 _ _ _ r21_16] at h21
  let m22 := writeAdvanced base 21 m21 .x13 (q.realtime)
  have l22 : Live p s base m22 22 := l21.written .x13 _ rfl rfl
  change Prefix p base stop state m21 [event base 21 (some ((state+8#64),8))] m22 at h21
  have r22_16 : m22.regs.get? .x16 = some (state) := by
    simp (disch := decide) only [m22,m21,stored,patch_regs,writeAdvanced,finishAt,prepared,
      read_put,read_put_other,ptr]
  have r22_13 : m22.regs.get? .x13 = some (q.realtime) := by
    simp (disch := decide) only [m22,m21,stored,patch_regs,writeAdvanced,finishAt,prepared,
      read_put,read_put_other,ptr]
  have h22 := store_prefix b .unix 22 l22 (word := q.realtime) (ptr := state)
    (.Regidx 13) (.Regidx 16) 48 rfl rfl
    (fun u regs => reg16 u _ (prep_read r22_16 regs (by decide)))
    (fun u regs => reg13 u _ (prep_read r22_13 regs (by decide)))
  rw [observe22 _ _ _ r22_16] at h22
  let m23 := stored 22 base (p.physical (state+48#64)) (q.realtime) m22
  have l23 : Live p s base m23 23 := l22.stored_next b .unix _ rfl
  have mem22 := stored_memory (p:=p) (t:=m22) 22 base (state+48#64) (q.realtime) (show m22.mem = t.mem from rfl)
  have r23_16 : m23.regs.get? .x16 = some (state) := by
    simp (disch := decide) only [m23,m22,m21,stored,patch_regs,writeAdvanced,finishAt,prepared,
      read_put,read_put_other,ptr]
  have h23 := op23 b l23 r23_16
  let m24 := writeAdvanced base 23 m23 .x10 (state+8#64)
  have l24 : Live p s base m24 24 := l23.written .x10 _ rfl rfl
  change Prefix p base stop state m23 [event base 23] m24 at h23
  have h24 := constant_prefix b l24.stable l24.image 24 l24.pc (.Regidx 11) .x11 (by decide) rfl 32 rfl put11
  rw [observe_quiet _ _ _ (by decide)] at h24
  let m25 := writeAdvanced base 24 m24 .x11 (32#64)
  have l25 : Live p s base m25 25 := l24.written .x11 _ rfl rfl
  change Prefix p base stop state m24 [event base 24] m25 at h24
  have h25 := constant_prefix b l25.stable l25.image 25 l25.pc (.Regidx 12) .x12 (by decide) rfl 0 rfl put12
  rw [observe_quiet _ _ _ (by decide)] at h25
  let m26 := writeAdvanced base 25 m25 .x12 (0#64)
  have l26 : Live p s base m26 26 := l25.written .x12 _ rfl rfl
  change Prefix p base stop state m25 [event base 25] m26 at h25
  have h26 := constant_prefix b l26.stable l26.image 26 l26.pc (.Regidx 17) .x17 (by decide) rfl 278 rfl put17
  rw [observe_quiet _ _ _ (by decide)] at h26
  let m27 := writeAdvanced base 26 m26 .x17 (278#64)
  have l27 : Live p s base m27 27 := l26.written .x17 _ rfl rfl
  change Prefix p base stop state m26 [event base 26] m27 at h26
  have r27_10 : m27.regs.get? .x10 = some (state+8#64) := by
    simp (disch := decide) only [m27,m26,m25,m24,m23,m22,m21,stored,patch_regs,writeAdvanced,finishAt,prepared,
      read_put,read_put_other,ptr]
  have r27_11 : m27.regs.get? .x11 = some (32#64) := by
    simp (disch := decide) only [m27,m26,m25,m24,m23,m22,m21,stored,patch_regs,writeAdvanced,finishAt,prepared,
      read_put,read_put_other,ptr]
  have r27_12 : m27.regs.get? .x12 = some (0#64) := by
    simp (disch := decide) only [m27,m26,m25,m24,m23,m22,m21,stored,patch_regs,writeAdvanced,finishAt,prepared,
      read_put,read_put_other,ptr]
  have r27_17 : m27.regs.get? .x17 = some (278#64) := by
    simp (disch := decide) only [m27,m26,m25,m24,m23,m22,m21,stored,patch_regs,writeAdvanced,finishAt,prepared,
      read_put,read_put_other,ptr]
  have r27_16 : m27.regs.get? .x16 = some (state) := by
    simp (disch := decide) only [m27,m26,m25,m24,m23,m22,m21,stored,patch_regs,writeAdvanced,finishAt,prepared,
      read_put,read_put_other,ptr]
  refine ⟨m27,h21.append (h22.append (h23.append (h24.append (h25.append (h26))))),l27,?_,r27_16,mem22⟩
  exact ⟨r27_10,r27_11,r27_12,r27_17⟩

end Libp2p.ShellClock.RISCV64
