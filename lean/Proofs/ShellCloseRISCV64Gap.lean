import Proofs.ShellCloseRISCV64Memory
namespace Libp2p.ShellClose.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers patchWord)
set_option maxRecDepth 19000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

variable {p : Placement} {s t v u : Machine} {base stop : Address} {state : Args}



theorem doGap (b : Boundary p s base state stop) (live : Live p s base t 12)
    {a n fd : Address}
    (in2 : t.regs.get? .x2 = some (state.frame))
    (in14 : t.regs.get? .x14 = some (0#64))
    (in16 : t.regs.get? .x16 = some (a))
    (in17 : t.regs.get? .x17 = some (n))
    (in10 : t.regs.get? .x10 = some (fd))
    (cmp : n + 18446744073709551595#64 = 0#64)
    : ∃ u, Prefix p base stop state t ([event base 12,event base 13,event base 14,event base 15,event base 16]) u ∧
      Live p s base u 19 ∧
      u.regs.get? .x2 = some (state.frame) ∧
      u.regs.get? .x16 = some (a + 8#64 + 32#64) ∧
      u.regs.get? .x17 = some (n) ∧
      u.regs.get? .x14 = some (0#64) ∧
      u.regs.get? .x10 = some (fd) ∧
      u.mem = t.mem := by
  let m12 := t
  have l12 : Live p s base m12 12 := live
  have r12_16 : m12.regs.get? .x16 = some (a) := by
    simp (disch := decide) only [m12,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in14,in16,in17,in10]
  have h12 := op12 b l12 r12_16
  let m13 := writeAdvanced base 12 m12 .x16 (a + 8#64)
  have l13 : Live p s base m13 13 := l12.written .x16 _ rfl rfl
  change Prefix p base stop state m12 [event base 12] m13 at h12
  have r13_17 : m13.regs.get? .x17 = some (n) := by
    simp (disch := decide) only [m13,m12,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in14,in16,in17,in10]
  have h13 := op13 b l13 r13_17
  let m14 := writeAdvanced base 13 m13 .x15 (n + 18446744073709551595#64)
  have l14 : Live p s base m14 14 := l13.written .x15 _ rfl rfl
  change Prefix p base stop state m13 [event base 13] m14 at h13
  have r14_15 : m14.regs.get? .x15 = some (n + 18446744073709551595#64) := by
    simp (disch := decide) only [m14,m13,m12,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in14,in16,in17,in10]
  have h14 := branch14 b l14 r14_15
  rw [if_neg (not_not_intro cmp)] at h14
  let m15 := fallthrough base 14 m14
  have l15 : Live p s base m15 15 := l14.fallen rfl
  have r15_16 : m15.regs.get? .x16 = some (a + 8#64) := by
    simp (disch := decide) only [m15,m14,m13,m12,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in14,in16,in17,in10]
  have h15 := op15 b l15 r15_16
  let m16 := writeAdvanced base 15 m15 .x16 (a + 8#64 + 32#64)
  have l16 : Live p s base m16 16 := l15.written .x16 _ rfl rfl
  change Prefix p base stop state m15 [event base 15] m16 at h15
  have h16 := branch16 b l16
  let m17 := jumpAdvanced base 16 m16 (sitePC base 19)
  have l17 : Live p s base m17 19 := l16.jumped
  have r17_2 : m17.regs.get? .x2 = some (state.frame) := by
    simp (disch := decide) only [m17,m16,m15,m14,m13,m12,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in14,in16,in17,in10]
  have r17_16 : m17.regs.get? .x16 = some (a + 8#64 + 32#64) := by
    simp (disch := decide) only [m17,m16,m15,m14,m13,m12,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in14,in16,in17,in10]
  have r17_17 : m17.regs.get? .x17 = some (n) := by
    simp (disch := decide) only [m17,m16,m15,m14,m13,m12,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in14,in16,in17,in10]
  have r17_14 : m17.regs.get? .x14 = some (0#64) := by
    simp (disch := decide) only [m17,m16,m15,m14,m13,m12,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in14,in16,in17,in10]
  have r17_10 : m17.regs.get? .x10 = some (fd) := by
    simp (disch := decide) only [m17,m16,m15,m14,m13,m12,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in14,in16,in17,in10]
  exact ⟨m17,h12.append (h13.append (h14.append (h15.append (h16)))),l17,r17_2,r17_16,r17_17,r17_14,r17_10,rfl⟩

end Libp2p.ShellClose.RISCV64
