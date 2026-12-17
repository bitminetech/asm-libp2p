import Proofs.ShellCloseRISCV64Memory
namespace Libp2p.ShellClose.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers patchWord)
set_option maxRecDepth 19000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

variable {p : Placement} {s t v u : Machine} {base stop : Address} {state : Args}



theorem doReload (b : Boundary p s base state stop) (live : Live p s base t 26)
    {a d n : Address}
    (in2 : t.regs.get? .x2 = some (state.frame))
    (val26 : mappedBytes (p.view t) (state.frame+24#64) 8 = a)
    (val27 : mappedBytes (p.view t) (state.frame+32#64) 8 = n)
    (val28 : mappedBytes (p.view t) (state.frame+40#64) 8 = d)
    : ∃ u, Prefix p base stop state t ([event base 26 (some ((state.frame+24#64),8)),event base 27 (some ((state.frame+32#64),8)),event base 28 (some ((state.frame+40#64),8))]) u ∧
      Live p s base u 29 ∧
      u.regs.get? .x2 = some (state.frame) ∧
      u.regs.get? .x16 = some (a) ∧
      u.regs.get? .x17 = some (n) ∧
      u.regs.get? .x14 = some (d) ∧
      u.mem = t.mem := by
  let m26 := t
  have l26 : Live p s base m26 26 := live
  have r26_2 : m26.regs.get? .x2 = some (state.frame) := by
    simp (disch := decide) only [m26,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2]
  have h26 := field_prefix b l26.stable l26.image 26 l26.pc
    (ptr := state.frame) (address := (state.frame+24#64)) (.Regidx 16) (.Regidx 2) 24 rfl rfl
    (loan := (.wordAt (scratch b 24 (by decide) (by decide)))) (scratch b 24 (by decide) (by decide)).aligned
    (fun u regs => reg2 u _ (prep_read r26_2 regs (by decide))) .x16 rfl (by decide) put16
  have v26 : mappedBytes (p.view m26) (state.frame+24#64) 8 = a := val26
  rw [v26, observe26 _ _ _ r26_2] at h26
  let m27 := writeAdvanced base 26 m26 .x16 (a)
  have l27 : Live p s base m27 27 := l26.written .x16 _ rfl rfl
  change Prefix p base stop state m26 [event base 26 (some ((state.frame+24#64),8))] m27 at h26
  have r27_2 : m27.regs.get? .x2 = some (state.frame) := by
    simp (disch := decide) only [m27,m26,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2]
  have h27 := field_prefix b l27.stable l27.image 27 l27.pc
    (ptr := state.frame) (address := (state.frame+32#64)) (.Regidx 17) (.Regidx 2) 32 rfl rfl
    (loan := (.wordAt (scratch b 32 (by decide) (by decide)))) (scratch b 32 (by decide) (by decide)).aligned
    (fun u regs => reg2 u _ (prep_read r27_2 regs (by decide))) .x17 rfl (by decide) put17
  have v27 : mappedBytes (p.view m27) (state.frame+32#64) 8 = n := val27
  rw [v27, observe27 _ _ _ r27_2] at h27
  let m28 := writeAdvanced base 27 m27 .x17 (n)
  have l28 : Live p s base m28 28 := l27.written .x17 _ rfl rfl
  change Prefix p base stop state m27 [event base 27 (some ((state.frame+32#64),8))] m28 at h27
  have r28_2 : m28.regs.get? .x2 = some (state.frame) := by
    simp (disch := decide) only [m28,m27,m26,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2]
  have h28 := field_prefix b l28.stable l28.image 28 l28.pc
    (ptr := state.frame) (address := (state.frame+40#64)) (.Regidx 14) (.Regidx 2) 40 rfl rfl
    (loan := (.wordAt (scratch b 40 (by decide) (by decide)))) (scratch b 40 (by decide) (by decide)).aligned
    (fun u regs => reg2 u _ (prep_read r28_2 regs (by decide))) .x14 rfl (by decide) put14
  have v28 : mappedBytes (p.view m28) (state.frame+40#64) 8 = d := val28
  rw [v28, observe28 _ _ _ r28_2] at h28
  let m29 := writeAdvanced base 28 m28 .x14 (d)
  have l29 : Live p s base m29 29 := l28.written .x14 _ rfl rfl
  change Prefix p base stop state m28 [event base 28 (some ((state.frame+40#64),8))] m29 at h28
  have r29_2 : m29.regs.get? .x2 = some (state.frame) := by
    simp (disch := decide) only [m29,m28,m27,m26,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2]
  have r29_16 : m29.regs.get? .x16 = some (a) := by
    simp (disch := decide) only [m29,m28,m27,m26,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2]
  have r29_17 : m29.regs.get? .x17 = some (n) := by
    simp (disch := decide) only [m29,m28,m27,m26,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2]
  have r29_14 : m29.regs.get? .x14 = some (d) := by
    simp (disch := decide) only [m29,m28,m27,m26,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2]
  exact ⟨m29,h26.append (h27.append (h28)),l29,r29_2,r29_16,r29_17,r29_14,rfl⟩

end Libp2p.ShellClose.RISCV64
