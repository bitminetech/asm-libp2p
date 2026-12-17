import Proofs.ShellCloseRISCV64Memory
namespace Libp2p.ShellClose.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers patchWord)
set_option maxRecDepth 19000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

variable {p : Placement} {s t v u : Machine} {base stop : Address} {state : Args}



theorem doSend (b : Boundary p s base state stop) (live : Live p s base t 21)
    {a d fd n : Address}
    (in2 : t.regs.get? .x2 = some (state.frame))
    (in16 : t.regs.get? .x16 = some (a))
    (in17 : t.regs.get? .x17 = some (n))
    (in14 : t.regs.get? .x14 = some (d))
    (in10 : t.regs.get? .x10 = some (fd))
    : ∃ u, Prefix p base stop state t ([event base 21 (some ((state.frame+24#64),8)),event base 22 (some ((state.frame+32#64),8)),event base 23 (some ((state.frame+40#64),8)),event base 24]) u ∧
      Live p s base u 25 ∧
      u.regs.get? .x2 = some (state.frame) ∧
      u.regs.get? .x16 = some (a) ∧
      u.regs.get? .x17 = some (57#64) ∧
      u.regs.get? .x14 = some (d) ∧
      u.regs.get? .x10 = some (fd) ∧
      u.mem = (store p (store p (store p t (state.frame+24#64) (a)) (state.frame+32#64) (n)) (state.frame+40#64) (d)).mem := by
  let m21 := t
  have l21 : Live p s base m21 21 := live
  have r21_2 : m21.regs.get? .x2 = some (state.frame) := by
    simp (disch := decide) only [m21,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in16,in17,in14,in10]
  have r21_16 : m21.regs.get? .x16 = some (a) := by
    simp (disch := decide) only [m21,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in16,in17,in14,in10]
  have slot21 : Slot state (state.frame+24#64) := (scratch b 24 (by decide) (by decide))
  have h21 := store_prefix b slot21 21 l21 (word := a) (ptr := state.frame)
    (.Regidx 16) (.Regidx 2) 24 rfl rfl
    (fun u regs => reg2 u _ (prep_read r21_2 regs (by decide)))
    (fun u regs => reg16 u _ (prep_read r21_16 regs (by decide)))
  rw [observe21 _ _ _ r21_2] at h21
  let m22 := stored 21 base (p.physical (state.frame+24#64)) (a) m21
  have l22 : Live p s base m22 22 := l21.stored_next b slot21 _ rfl
  have mem21 := stored_memory (p:=p) (t:=m21) 21 base (state.frame+24#64) (a) (show m21.mem = t.mem from rfl)
  have r22_2 : m22.regs.get? .x2 = some (state.frame) := by
    simp (disch := decide) only [m22,m21,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in16,in17,in14,in10]
  have r22_17 : m22.regs.get? .x17 = some (n) := by
    simp (disch := decide) only [m22,m21,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in16,in17,in14,in10]
  have slot22 : Slot state (state.frame+32#64) := (scratch b 32 (by decide) (by decide))
  have h22 := store_prefix b slot22 22 l22 (word := n) (ptr := state.frame)
    (.Regidx 17) (.Regidx 2) 32 rfl rfl
    (fun u regs => reg2 u _ (prep_read r22_2 regs (by decide)))
    (fun u regs => reg17 u _ (prep_read r22_17 regs (by decide)))
  rw [observe22 _ _ _ r22_2] at h22
  let m23 := stored 22 base (p.physical (state.frame+32#64)) (n) m22
  have l23 : Live p s base m23 23 := l22.stored_next b slot22 _ rfl
  have mem22 := stored_memory (p:=p) (t:=m22) 22 base (state.frame+32#64) (n) mem21
  have r23_2 : m23.regs.get? .x2 = some (state.frame) := by
    simp (disch := decide) only [m23,m22,m21,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in16,in17,in14,in10]
  have r23_14 : m23.regs.get? .x14 = some (d) := by
    simp (disch := decide) only [m23,m22,m21,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in16,in17,in14,in10]
  have slot23 : Slot state (state.frame+40#64) := (scratch b 40 (by decide) (by decide))
  have h23 := store_prefix b slot23 23 l23 (word := d) (ptr := state.frame)
    (.Regidx 14) (.Regidx 2) 40 rfl rfl
    (fun u regs => reg2 u _ (prep_read r23_2 regs (by decide)))
    (fun u regs => reg14 u _ (prep_read r23_14 regs (by decide)))
  rw [observe23 _ _ _ r23_2] at h23
  let m24 := stored 23 base (p.physical (state.frame+40#64)) (d) m23
  have l24 : Live p s base m24 24 := l23.stored_next b slot23 _ rfl
  have mem23 := stored_memory (p:=p) (t:=m23) 23 base (state.frame+40#64) (d) mem22
  have h24 := constant_prefix b l24.stable l24.image 24 l24.pc (.Regidx 17) .x17 (by decide) rfl 57 rfl put17
  rw [observe_quiet _ _ _ (by decide)] at h24
  let m25 := writeAdvanced base 24 m24 .x17 (57#64)
  have l25 : Live p s base m25 25 := l24.written .x17 _ rfl rfl
  change Prefix p base stop state m24 [event base 24] m25 at h24
  have r25_2 : m25.regs.get? .x2 = some (state.frame) := by
    simp (disch := decide) only [m25,m24,m23,m22,m21,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in16,in17,in14,in10]
  have r25_16 : m25.regs.get? .x16 = some (a) := by
    simp (disch := decide) only [m25,m24,m23,m22,m21,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in16,in17,in14,in10]
  have r25_17 : m25.regs.get? .x17 = some (57#64) := by
    simp (disch := decide) only [m25,m24,m23,m22,m21,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in16,in17,in14,in10]
  have r25_14 : m25.regs.get? .x14 = some (d) := by
    simp (disch := decide) only [m25,m24,m23,m22,m21,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in16,in17,in14,in10]
  have r25_10 : m25.regs.get? .x10 = some (fd) := by
    simp (disch := decide) only [m25,m24,m23,m22,m21,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in16,in17,in14,in10]
  exact ⟨m25,h21.append (h22.append (h23.append (h24))),l25,r25_2,r25_16,r25_17,r25_14,r25_10,mem23⟩

end Libp2p.ShellClose.RISCV64
