import Proofs.ShellListenRISCV64Memory
namespace Libp2p.ShellListen.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers patchWord)
set_option maxRecDepth 19000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

variable {p : Placement} {s t v u : Machine} {base stop : Address} {state : Args}



theorem doLocalName (b : Boundary p s base state stop) (live : Live p s base t 68)
    {fd : Address}
    (in2 : t.regs.get? .x2 = some (state.frame))
    (in9 : t.regs.get? .x9 = some (state.ctx))
    (in18 : t.regs.get? .x18 = some (state.input))
    (in19 : t.regs.get? .x19 = some (state.result))
    (in22 : t.regs.get? .x22 = some (fd))
    : ∃ u, Prefix p base stop state t ([event base 68,event base 69 (some ((state.frame+192#64),8)),event base 70,event base 71,event base 72,event base 73]) u ∧
      Live p s base u 74 ∧
      u.regs.get? .x2 = some (state.frame) ∧
      u.regs.get? .x9 = some (state.ctx) ∧
      u.regs.get? .x18 = some (state.input) ∧
      u.regs.get? .x19 = some (state.result) ∧
      u.regs.get? .x22 = some (fd) ∧
      u.regs.get? .x10 = some (fd) ∧
      u.regs.get? .x11 = some ((state.frame + 64#64)) ∧
      u.regs.get? .x12 = some ((state.frame + 192#64)) ∧
      u.regs.get? .x17 = some (204#64) ∧
      u.mem = (store p t (state.frame+192#64) (128#64)).mem := by
  let m68 := t
  have l68 : Live p s base m68 68 := live
  have h68 := op68 b l68
  let m69 := writeAdvanced base 68 m68 .x5 (128#64)
  have l69 : Live p s base m69 69 := l68.written .x5 _ rfl rfl
  change Prefix p base stop state m68 [event base 68] m69 at h68
  have r69_2 : m69.regs.get? .x2 = some (state.frame) := by
    simp (disch := decide) only [m69,m68,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in22]
  have r69_5 : m69.regs.get? .x5 = some (128#64) := by
    simp (disch := decide) only [m69,m68,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in22]
  have slot69 : Slot state (state.frame+192#64) := (scratch b 192 (by decide) (by decide))
  have h69 := store_prefix b slot69 69 l69 (word := 128#64) (ptr := state.frame)
    (.Regidx 5) (.Regidx 2) 192 rfl rfl
    (fun u regs => reg2 u _ (prep_read r69_2 regs (by decide)))
    (fun u regs => reg5 u _ (prep_read r69_5 regs (by decide)))
  rw [observe69 _ _ _ r69_2] at h69
  let m70 := stored 69 base (p.physical (state.frame+192#64)) (128#64) m69
  have l70 : Live p s base m70 70 := l69.stored_next b slot69 _ rfl
  have mem69 := stored_memory (p:=p) (t:=m69) 69 base (state.frame+192#64) (128#64) (show m69.mem = t.mem from rfl)
  have r70_22 : m70.regs.get? .x22 = some (fd) := by
    simp (disch := decide) only [m70,m69,m68,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in22]
  have h70 := op70 b l70 r70_22
  rw [BitVec.add_zero] at h70
  let m71 := writeAdvanced base 70 m70 .x10 (fd)
  have l71 : Live p s base m71 71 := l70.written .x10 _ rfl rfl
  change Prefix p base stop state m70 [event base 70] m71 at h70
  have r71_2 : m71.regs.get? .x2 = some (state.frame) := by
    simp (disch := decide) only [m71,m70,m69,m68,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in22]
  have h71 := op71 b l71 r71_2
  let m72 := writeAdvanced base 71 m71 .x11 ((state.frame + 64#64))
  have l72 : Live p s base m72 72 := l71.written .x11 _ rfl rfl
  change Prefix p base stop state m71 [event base 71] m72 at h71
  have r72_2 : m72.regs.get? .x2 = some (state.frame) := by
    simp (disch := decide) only [m72,m71,m70,m69,m68,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in22]
  have h72 := op72 b l72 r72_2
  let m73 := writeAdvanced base 72 m72 .x12 ((state.frame + 192#64))
  have l73 : Live p s base m73 73 := l72.written .x12 _ rfl rfl
  change Prefix p base stop state m72 [event base 72] m73 at h72
  have h73 := op73 b l73
  let m74 := writeAdvanced base 73 m73 .x17 (204#64)
  have l74 : Live p s base m74 74 := l73.written .x17 _ rfl rfl
  change Prefix p base stop state m73 [event base 73] m74 at h73
  have r74_2 : m74.regs.get? .x2 = some (state.frame) := by
    simp (disch := decide) only [m74,m73,m72,m71,m70,m69,m68,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in22]
  have r74_9 : m74.regs.get? .x9 = some (state.ctx) := by
    simp (disch := decide) only [m74,m73,m72,m71,m70,m69,m68,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in22]
  have r74_18 : m74.regs.get? .x18 = some (state.input) := by
    simp (disch := decide) only [m74,m73,m72,m71,m70,m69,m68,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in22]
  have r74_19 : m74.regs.get? .x19 = some (state.result) := by
    simp (disch := decide) only [m74,m73,m72,m71,m70,m69,m68,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in22]
  have r74_22 : m74.regs.get? .x22 = some (fd) := by
    simp (disch := decide) only [m74,m73,m72,m71,m70,m69,m68,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in22]
  have r74_10 : m74.regs.get? .x10 = some (fd) := by
    simp (disch := decide) only [m74,m73,m72,m71,m70,m69,m68,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in22]
  have r74_11 : m74.regs.get? .x11 = some ((state.frame + 64#64)) := by
    simp (disch := decide) only [m74,m73,m72,m71,m70,m69,m68,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in22]
  have r74_12 : m74.regs.get? .x12 = some ((state.frame + 192#64)) := by
    simp (disch := decide) only [m74,m73,m72,m71,m70,m69,m68,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in22]
  have r74_17 : m74.regs.get? .x17 = some (204#64) := by
    simp (disch := decide) only [m74,m73,m72,m71,m70,m69,m68,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in22]
  exact ⟨m74,h68.append (h69.append (h70.append (h71.append (h72.append (h73))))),l74,r74_2,r74_9,r74_18,r74_19,r74_22,r74_10,r74_11,r74_12,r74_17,mem69⟩

end Libp2p.ShellListen.RISCV64
