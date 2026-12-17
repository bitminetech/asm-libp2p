import Proofs.ShellCloseRISCV64Memory
namespace Libp2p.ShellClose.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers patchWord)
set_option maxRecDepth 19000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

variable {p : Placement} {s t v u : Machine} {base stop : Address} {state : Args}



theorem doDone (b : Boundary p s base state stop) (live : Live p s base t 31)
    (in2 : t.regs.get? .x2 = some (state.frame))
    (in14 : t.regs.get? .x14 = some (state.stride))
    (val31 : mappedBytes (p.view t) (state.frame+16#64) 8 = state.ctx)
    (cmp : state.stride ≠ 0#64)
    : ∃ u, Prefix p base stop state t ([event base 31 (some ((state.frame+16#64),8)),event base 32]) u ∧
      Live p s base u 38 ∧
      u.regs.get? .x2 = some (state.frame) ∧
      u.mem = t.mem := by
  let m31 := t
  have l31 : Live p s base m31 31 := live
  have r31_2 : m31.regs.get? .x2 = some (state.frame) := by
    simp (disch := decide) only [m31,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in14]
  have h31 := field_prefix b l31.stable l31.image 31 l31.pc
    (ptr := state.frame) (address := (state.frame+16#64)) (.Regidx 10) (.Regidx 2) 16 rfl rfl
    (loan := (.wordAt (scratch b 16 (by decide) (by decide)))) (scratch b 16 (by decide) (by decide)).aligned
    (fun u regs => reg2 u _ (prep_read r31_2 regs (by decide))) .x10 rfl (by decide) put10
  have v31 : mappedBytes (p.view m31) (state.frame+16#64) 8 = state.ctx := val31
  rw [v31, observe31 _ _ _ r31_2] at h31
  let m32 := writeAdvanced base 31 m31 .x10 (state.ctx)
  have l32 : Live p s base m32 32 := l31.written .x10 _ rfl rfl
  change Prefix p base stop state m31 [event base 31 (some ((state.frame+16#64),8))] m32 at h31
  have r32_14 : m32.regs.get? .x14 = some (state.stride) := by
    simp (disch := decide) only [m32,m31,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in14]
  have h32 := branch32 b l32 r32_14
  rw [if_pos cmp] at h32
  let m33 := jumpAdvanced base 32 m32 (sitePC base 38)
  have l33 : Live p s base m33 38 := l32.jumped
  have r33_2 : m33.regs.get? .x2 = some (state.frame) := by
    simp (disch := decide) only [m33,m32,m31,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in14]
  exact ⟨m33,h31.append (h32),l33,r33_2,rfl⟩

end Libp2p.ShellClose.RISCV64
