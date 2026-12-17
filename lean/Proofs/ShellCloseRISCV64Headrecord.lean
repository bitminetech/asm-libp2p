import Proofs.ShellCloseRISCV64Memory
namespace Libp2p.ShellClose.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers patchWord)
set_option maxRecDepth 19000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

variable {p : Placement} {s t v u : Machine} {base stop : Address} {state : Args}



theorem doHeadrecord (b : Boundary p s base state stop) (live : Live p s base t 8)
    {a d n fd : Address}
    (in2 : t.regs.get? .x2 = some (state.frame))
    (in14 : t.regs.get? .x14 = some (d))
    (in16 : t.regs.get? .x16 = some (a))
    (in17 : t.regs.get? .x17 = some (n))
    (val8 : mappedBytes (p.view t) a 8 = fd)
    (sl0 : Slot state a)
    (cmp : d ≠ 0#64)
    : ∃ u, Prefix p base stop state t ([event base 8 (some (a,8)),event base 9,event base 10 (some (a,8)),event base 11]) u ∧
      Live p s base u 17 ∧
      u.regs.get? .x2 = some (state.frame) ∧
      u.regs.get? .x16 = some (a) ∧
      u.regs.get? .x17 = some (n) ∧
      u.regs.get? .x14 = some (d) ∧
      u.regs.get? .x10 = some (fd) ∧
      u.mem = (store p t a (18446744073709551615#64)).mem := by
  let m8 := t
  have l8 : Live p s base m8 8 := live
  have r8_16 : m8.regs.get? .x16 = some (a) := by
    simp (disch := decide) only [m8,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in14,in16,in17]
  have h8 := field_prefix b l8.stable l8.image 8 l8.pc
    (ptr := a) (address := a) (.Regidx 10) (.Regidx 16) 0 rfl (BitVec.add_zero _)
    (loan := (.wordAt sl0)) sl0.aligned
    (fun u regs => reg16 u _ (prep_read r8_16 regs (by decide))) .x10 rfl (by decide) put10
  have v8 : mappedBytes (p.view m8) a 8 = fd := val8
  rw [v8, observe8 _ _ _ r8_16] at h8
  let m9 := writeAdvanced base 8 m8 .x10 (fd)
  have l9 : Live p s base m9 9 := l8.written .x10 _ rfl rfl
  change Prefix p base stop state m8 [event base 8 (some (a,8))] m9 at h8
  have h9 := constant_prefix b l9.stable l9.image 9 l9.pc (.Regidx 15) .x15 (by decide) rfl 4095 rfl put15
  rw [observe_quiet _ _ _ (by decide)] at h9
  let m10 := writeAdvanced base 9 m9 .x15 (18446744073709551615#64)
  have l10 : Live p s base m10 10 := l9.written .x15 _ rfl rfl
  change Prefix p base stop state m9 [event base 9] m10 at h9
  have r10_16 : m10.regs.get? .x16 = some (a) := by
    simp (disch := decide) only [m10,m9,m8,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in14,in16,in17]
  have r10_15 : m10.regs.get? .x15 = some (18446744073709551615#64) := by
    simp (disch := decide) only [m10,m9,m8,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in14,in16,in17]
  have slot10 : Slot state a := sl0
  have h10 := store_prefix b slot10 10 l10 (word := 18446744073709551615#64) (ptr := a)
    (.Regidx 15) (.Regidx 16) 0 rfl (BitVec.add_zero _)
    (fun u regs => reg16 u _ (prep_read r10_16 regs (by decide)))
    (fun u regs => reg15 u _ (prep_read r10_15 regs (by decide)))
  rw [observe10 _ _ _ r10_16] at h10
  let m11 := stored 10 base (p.physical a) (18446744073709551615#64) m10
  have l11 : Live p s base m11 11 := l10.stored_next b slot10 _ rfl
  have mem10 := stored_memory (p:=p) (t:=m10) 10 base a (18446744073709551615#64) (show m10.mem = t.mem from rfl)
  change Prefix p base stop state m10 [event base 10 (some (a,8))] m11 at h10
  have r11_14 : m11.regs.get? .x14 = some (d) := by
    simp (disch := decide) only [m11,m10,m9,m8,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in14,in16,in17]
  have h11 := branch11 b l11 r11_14
  rw [if_pos cmp] at h11
  let m12 := jumpAdvanced base 11 m11 (sitePC base 17)
  have l12 : Live p s base m12 17 := l11.jumped
  have r12_2 : m12.regs.get? .x2 = some (state.frame) := by
    simp (disch := decide) only [m12,m11,m10,m9,m8,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in14,in16,in17]
  have r12_16 : m12.regs.get? .x16 = some (a) := by
    simp (disch := decide) only [m12,m11,m10,m9,m8,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in14,in16,in17]
  have r12_17 : m12.regs.get? .x17 = some (n) := by
    simp (disch := decide) only [m12,m11,m10,m9,m8,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in14,in16,in17]
  have r12_14 : m12.regs.get? .x14 = some (d) := by
    simp (disch := decide) only [m12,m11,m10,m9,m8,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in14,in16,in17]
  have r12_10 : m12.regs.get? .x10 = some (fd) := by
    simp (disch := decide) only [m12,m11,m10,m9,m8,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in14,in16,in17]
  exact ⟨m12,h8.append (h9.append (h10.append (h11))),l12,r12_2,r12_16,r12_17,r12_14,r12_10,mem10⟩

end Libp2p.ShellClose.RISCV64
