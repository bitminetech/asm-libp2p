import Proofs.ShellCloseRISCV64Memory
namespace Libp2p.ShellClose.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers patchWord)
set_option maxRecDepth 19000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

variable {p : Placement} {s t v u : Machine} {base stop : Address} {state : Args}



theorem doSwitch (b : Boundary p s base state stop) (live : Live p s base t 31)
    (in2 : t.regs.get? .x2 = some (state.frame))
    (in14 : t.regs.get? .x14 = some (0#64))
    (val31 : mappedBytes (p.view t) (state.frame+16#64) 8 = state.ctx)
    (val33 : mappedBytes (p.view t) (state.ctx+88#64) 8 = state.entries)
    (val35 : mappedBytes (p.view t) (state.ctx+8#64) 8 = word state.capacity)
    (val36 : mappedBytes (p.view t) (state.ctx+24#64) 8 = state.stride)
    (cap : 264 ≤ state.size.toNat)
    : ∃ u, Prefix p base stop state t ([event base 31 (some ((state.frame+16#64),8)),event base 32,event base 33 (some ((state.ctx+88#64),8)),event base 34,event base 35 (some ((state.ctx+8#64),8)),event base 36 (some ((state.ctx+24#64),8)),event base 37]) u ∧
      Live p s base u 8 ∧
      u.regs.get? .x2 = some (state.frame) ∧
      u.regs.get? .x16 = some (state.ctx + state.entries) ∧
      u.regs.get? .x17 = some (word state.capacity) ∧
      u.regs.get? .x14 = some (state.stride) ∧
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
  have r32_14 : m32.regs.get? .x14 = some (0#64) := by
    simp (disch := decide) only [m32,m31,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in14]
  have h32 := branch32 b l32 r32_14
  rw [if_neg (by decide)] at h32
  let m33 := fallthrough base 32 m32
  have l33 : Live p s base m33 33 := l32.fallen rfl
  have r33_10 : m33.regs.get? .x10 = some (state.ctx) := by
    simp (disch := decide) only [m33,m32,m31,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in14]
  have h33 := field_prefix b l33.stable l33.image 33 l33.pc
    (ptr := state.ctx) (address := (state.ctx+88#64)) (.Regidx 16) (.Regidx 10) 88 rfl rfl
    (loan := (.wordAt (dataSlot b 88 (by omega) (by decide)))) (dataSlot b 88 (by omega) (by decide)).aligned
    (fun u regs => reg10 u _ (prep_read r33_10 regs (by decide))) .x16 rfl (by decide) put16
  have v33 : mappedBytes (p.view m33) (state.ctx+88#64) 8 = state.entries := val33
  rw [v33, observe33 _ _ _ r33_10] at h33
  let m34 := writeAdvanced base 33 m33 .x16 (state.entries)
  have l34 : Live p s base m34 34 := l33.written .x16 _ rfl rfl
  change Prefix p base stop state m33 [event base 33 (some ((state.ctx+88#64),8))] m34 at h33
  have r34_10 : m34.regs.get? .x10 = some (state.ctx) := by
    simp (disch := decide) only [m34,m33,m32,m31,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in14]
  have r34_16 : m34.regs.get? .x16 = some (state.entries) := by
    simp (disch := decide) only [m34,m33,m32,m31,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in14]
  have h34 := op34 b l34 r34_10 r34_16
  let m35 := writeAdvanced base 34 m34 .x16 (state.ctx + state.entries)
  have l35 : Live p s base m35 35 := l34.written .x16 _ rfl rfl
  change Prefix p base stop state m34 [event base 34] m35 at h34
  have r35_10 : m35.regs.get? .x10 = some (state.ctx) := by
    simp (disch := decide) only [m35,m34,m33,m32,m31,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in14]
  have h35 := field_prefix b l35.stable l35.image 35 l35.pc
    (ptr := state.ctx) (address := (state.ctx+8#64)) (.Regidx 17) (.Regidx 10) 8 rfl rfl
    (loan := (.wordAt (dataSlot b 8 (by omega) (by decide)))) (dataSlot b 8 (by omega) (by decide)).aligned
    (fun u regs => reg10 u _ (prep_read r35_10 regs (by decide))) .x17 rfl (by decide) put17
  have v35 : mappedBytes (p.view m35) (state.ctx+8#64) 8 = word state.capacity := val35
  rw [v35, observe35 _ _ _ r35_10] at h35
  let m36 := writeAdvanced base 35 m35 .x17 (word state.capacity)
  have l36 : Live p s base m36 36 := l35.written .x17 _ rfl rfl
  change Prefix p base stop state m35 [event base 35 (some ((state.ctx+8#64),8))] m36 at h35
  have r36_10 : m36.regs.get? .x10 = some (state.ctx) := by
    simp (disch := decide) only [m36,m35,m34,m33,m32,m31,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in14]
  have h36 := field_prefix b l36.stable l36.image 36 l36.pc
    (ptr := state.ctx) (address := (state.ctx+24#64)) (.Regidx 14) (.Regidx 10) 24 rfl rfl
    (loan := (.wordAt (dataSlot b 24 (by omega) (by decide)))) (dataSlot b 24 (by omega) (by decide)).aligned
    (fun u regs => reg10 u _ (prep_read r36_10 regs (by decide))) .x14 rfl (by decide) put14
  have v36 : mappedBytes (p.view m36) (state.ctx+24#64) 8 = state.stride := val36
  rw [v36, observe36 _ _ _ r36_10] at h36
  let m37 := writeAdvanced base 36 m36 .x14 (state.stride)
  have l37 : Live p s base m37 37 := l36.written .x14 _ rfl rfl
  change Prefix p base stop state m36 [event base 36 (some ((state.ctx+24#64),8))] m37 at h36
  have h37 := branch37 b l37
  let m38 := jumpAdvanced base 37 m37 (sitePC base 8)
  have l38 : Live p s base m38 8 := l37.jumped
  have r38_2 : m38.regs.get? .x2 = some (state.frame) := by
    simp (disch := decide) only [m38,m37,m36,m35,m34,m33,m32,m31,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in14]
  have r38_16 : m38.regs.get? .x16 = some (state.ctx + state.entries) := by
    simp (disch := decide) only [m38,m37,m36,m35,m34,m33,m32,m31,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in14]
  have r38_17 : m38.regs.get? .x17 = some (word state.capacity) := by
    simp (disch := decide) only [m38,m37,m36,m35,m34,m33,m32,m31,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in14]
  have r38_14 : m38.regs.get? .x14 = some (state.stride) := by
    simp (disch := decide) only [m38,m37,m36,m35,m34,m33,m32,m31,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in14]
  exact ⟨m38,h31.append (h32.append (h33.append (h34.append (h35.append (h36.append (h37)))))),l38,r38_2,r38_16,r38_17,r38_14,rfl⟩

end Libp2p.ShellClose.RISCV64
