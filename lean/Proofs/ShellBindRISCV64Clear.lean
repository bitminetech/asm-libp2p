import Proofs.ShellBindRISCV64Memory
namespace Libp2p.ShellBind.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers patchWord)
set_option maxRecDepth 19000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

variable {p : Placement} {s t v u : Machine} {base stop : Address} {state : Args}



theorem doClear (b : Boundary p s base state stop) (live : Live p s base t 11)
    (in2 : t.regs.get? .x2 = some (state.frame))
    (in9 : t.regs.get? .x9 = some (state.ctx))
    (in18 : t.regs.get? .x18 = some (state.input))
    (in19 : t.regs.get? .x19 = some (state.result))
    : ∃ u, Prefix p base stop state t ([event base 11 (some (state.result,8)),event base 12 (some ((state.result+8#64),8)),event base 13 (some ((state.result+16#64),8)),event base 14 (some ((state.result+24#64),8)),event base 15 (some ((state.result+32#64),8)),event base 16 (some ((state.result+40#64),8))]) u ∧
      Live p s base u 17 ∧
      u.regs.get? .x2 = some (state.frame) ∧
      u.regs.get? .x9 = some (state.ctx) ∧
      u.regs.get? .x18 = some (state.input) ∧
      u.regs.get? .x19 = some (state.result) ∧
      u.mem = (store p (store p (store p (store p (store p (store p t state.result (0#64)) (state.result+8#64) (0#64)) (state.result+16#64) (0#64)) (state.result+24#64) (0#64)) (state.result+32#64) (0#64)) (state.result+40#64) (0#64)).mem := by
  let m11 := t
  have l11 : Live p s base m11 11 := live
  have r11_19 : m11.regs.get? .x19 = some (state.result) := by
    simp (disch := decide) only [m11,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19]
  have slot11 : Slot state state.result := (by simpa [word] using resultSlot b 0 (by decide) (by decide))
  have h11 := store_prefix b slot11 11 l11 (word := 0#64) (ptr := state.result)
    (.Regidx 0) (.Regidx 19) 0 rfl (BitVec.add_zero _)
    (fun u regs => reg19 u _ (prep_read r11_19 regs (by decide)))
    (fun u _ => read_x0 u)
  rw [observe11 _ _ _ r11_19] at h11
  let m12 := stored 11 base (p.physical state.result) (0#64) m11
  have l12 : Live p s base m12 12 := l11.stored_next b slot11 _ rfl
  have mem11 := stored_memory (p:=p) (t:=m11) 11 base state.result (0#64) (show m11.mem = t.mem from rfl)
  change Prefix p base stop state m11 [event base 11 (some (state.result,8))] m12 at h11
  have r12_19 : m12.regs.get? .x19 = some (state.result) := by
    simp (disch := decide) only [m12,m11,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19]
  have slot12 : Slot state (state.result+8#64) := (resultSlot b 8 (by decide) (by decide))
  have h12 := store_prefix b slot12 12 l12 (word := 0#64) (ptr := state.result)
    (.Regidx 0) (.Regidx 19) 8 rfl rfl
    (fun u regs => reg19 u _ (prep_read r12_19 regs (by decide)))
    (fun u _ => read_x0 u)
  rw [observe12 _ _ _ r12_19] at h12
  let m13 := stored 12 base (p.physical (state.result+8#64)) (0#64) m12
  have l13 : Live p s base m13 13 := l12.stored_next b slot12 _ rfl
  have mem12 := stored_memory (p:=p) (t:=m12) 12 base (state.result+8#64) (0#64) mem11
  have r13_19 : m13.regs.get? .x19 = some (state.result) := by
    simp (disch := decide) only [m13,m12,m11,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19]
  have slot13 : Slot state (state.result+16#64) := (resultSlot b 16 (by decide) (by decide))
  have h13 := store_prefix b slot13 13 l13 (word := 0#64) (ptr := state.result)
    (.Regidx 0) (.Regidx 19) 16 rfl rfl
    (fun u regs => reg19 u _ (prep_read r13_19 regs (by decide)))
    (fun u _ => read_x0 u)
  rw [observe13 _ _ _ r13_19] at h13
  let m14 := stored 13 base (p.physical (state.result+16#64)) (0#64) m13
  have l14 : Live p s base m14 14 := l13.stored_next b slot13 _ rfl
  have mem13 := stored_memory (p:=p) (t:=m13) 13 base (state.result+16#64) (0#64) mem12
  have r14_19 : m14.regs.get? .x19 = some (state.result) := by
    simp (disch := decide) only [m14,m13,m12,m11,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19]
  have slot14 : Slot state (state.result+24#64) := (resultSlot b 24 (by decide) (by decide))
  have h14 := store_prefix b slot14 14 l14 (word := 0#64) (ptr := state.result)
    (.Regidx 0) (.Regidx 19) 24 rfl rfl
    (fun u regs => reg19 u _ (prep_read r14_19 regs (by decide)))
    (fun u _ => read_x0 u)
  rw [observe14 _ _ _ r14_19] at h14
  let m15 := stored 14 base (p.physical (state.result+24#64)) (0#64) m14
  have l15 : Live p s base m15 15 := l14.stored_next b slot14 _ rfl
  have mem14 := stored_memory (p:=p) (t:=m14) 14 base (state.result+24#64) (0#64) mem13
  have r15_19 : m15.regs.get? .x19 = some (state.result) := by
    simp (disch := decide) only [m15,m14,m13,m12,m11,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19]
  have slot15 : Slot state (state.result+32#64) := (resultSlot b 32 (by decide) (by decide))
  have h15 := store_prefix b slot15 15 l15 (word := 0#64) (ptr := state.result)
    (.Regidx 0) (.Regidx 19) 32 rfl rfl
    (fun u regs => reg19 u _ (prep_read r15_19 regs (by decide)))
    (fun u _ => read_x0 u)
  rw [observe15 _ _ _ r15_19] at h15
  let m16 := stored 15 base (p.physical (state.result+32#64)) (0#64) m15
  have l16 : Live p s base m16 16 := l15.stored_next b slot15 _ rfl
  have mem15 := stored_memory (p:=p) (t:=m15) 15 base (state.result+32#64) (0#64) mem14
  have r16_19 : m16.regs.get? .x19 = some (state.result) := by
    simp (disch := decide) only [m16,m15,m14,m13,m12,m11,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19]
  have slot16 : Slot state (state.result+40#64) := (resultSlot b 40 (by decide) (by decide))
  have h16 := store_prefix b slot16 16 l16 (word := 0#64) (ptr := state.result)
    (.Regidx 0) (.Regidx 19) 40 rfl rfl
    (fun u regs => reg19 u _ (prep_read r16_19 regs (by decide)))
    (fun u _ => read_x0 u)
  rw [observe16 _ _ _ r16_19] at h16
  let m17 := stored 16 base (p.physical (state.result+40#64)) (0#64) m16
  have l17 : Live p s base m17 17 := l16.stored_next b slot16 _ rfl
  have mem16 := stored_memory (p:=p) (t:=m16) 16 base (state.result+40#64) (0#64) mem15
  have r17_2 : m17.regs.get? .x2 = some (state.frame) := by
    simp (disch := decide) only [m17,m16,m15,m14,m13,m12,m11,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19]
  have r17_9 : m17.regs.get? .x9 = some (state.ctx) := by
    simp (disch := decide) only [m17,m16,m15,m14,m13,m12,m11,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19]
  have r17_18 : m17.regs.get? .x18 = some (state.input) := by
    simp (disch := decide) only [m17,m16,m15,m14,m13,m12,m11,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19]
  have r17_19 : m17.regs.get? .x19 = some (state.result) := by
    simp (disch := decide) only [m17,m16,m15,m14,m13,m12,m11,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19]
  exact ⟨m17,h11.append (h12.append (h13.append (h14.append (h15.append (h16))))),l17,r17_2,r17_9,r17_18,r17_19,mem16⟩

end Libp2p.ShellBind.RISCV64
