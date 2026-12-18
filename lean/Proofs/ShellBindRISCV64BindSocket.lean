import Proofs.ShellBindRISCV64Memory
namespace Libp2p.ShellBind.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers patchWord)
set_option maxRecDepth 19000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

variable {p : Placement} {s t v u : Machine} {base stop : Address} {state : Args}



theorem doBindSocket (b : Boundary p s base state stop) (live : Live p s base t 67)
    {fd : Address}
    (in2 : t.regs.get? .x2 = some (state.frame))
    (in9 : t.regs.get? .x9 = some (state.ctx))
    (in18 : t.regs.get? .x18 = some (state.input))
    (in19 : t.regs.get? .x19 = some (state.result))
    (in22 : t.regs.get? .x22 = some (fd))
    (val69 : mappedBytes (p.view t) (state.frame+192#64) 8 = ShellSockaddr.resultLength state.request.address)
    : ∃ u, Prefix p base stop state t ([event base 67,event base 68,event base 69 (some ((state.frame+192#64),8)),event base 70]) u ∧
      Live p s base u 71 ∧
      u.regs.get? .x2 = some (state.frame) ∧
      u.regs.get? .x9 = some (state.ctx) ∧
      u.regs.get? .x18 = some (state.input) ∧
      u.regs.get? .x19 = some (state.result) ∧
      u.regs.get? .x22 = some (fd) ∧
      u.regs.get? .x10 = some (fd) ∧
      u.regs.get? .x11 = some ((state.frame + 64#64)) ∧
      u.regs.get? .x12 = some (ShellSockaddr.resultLength state.request.address) ∧
      u.regs.get? .x17 = some (200#64) ∧
      u.mem = t.mem := by
  let m67 := t
  have l67 : Live p s base m67 67 := live
  have r67_22 : m67.regs.get? .x22 = some (fd) := by
    simp (disch := decide) only [m67,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in22]
  have h67 := op67 b l67 r67_22
  rw [BitVec.add_zero] at h67
  let m68 := writeAdvanced base 67 m67 .x10 (fd)
  have l68 : Live p s base m68 68 := l67.written .x10 _ rfl rfl
  change Prefix p base stop state m67 [event base 67] m68 at h67
  have r68_2 : m68.regs.get? .x2 = some (state.frame) := by
    simp (disch := decide) only [m68,m67,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in22]
  have h68 := op68 b l68 r68_2
  let m69 := writeAdvanced base 68 m68 .x11 ((state.frame + 64#64))
  have l69 : Live p s base m69 69 := l68.written .x11 _ rfl rfl
  change Prefix p base stop state m68 [event base 68] m69 at h68
  have r69_2 : m69.regs.get? .x2 = some (state.frame) := by
    simp (disch := decide) only [m69,m68,m67,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in22]
  have h69 := field_prefix b l69.stable l69.image 69 l69.pc
    (ptr := state.frame) (address := (state.frame+192#64)) (.Regidx 12) (.Regidx 2) 192 rfl rfl
    (loan := (.wordAt (scratch b 192 (by decide) (by decide)))) (scratch b 192 (by decide) (by decide)).aligned
    (fun u regs => reg2 u _ (prep_read r69_2 regs (by decide))) .x12 rfl (by decide) put12
  have v69 : mappedBytes (p.view m69) (state.frame+192#64) 8 = ShellSockaddr.resultLength state.request.address := val69
  rw [v69, observe69 _ _ _ r69_2] at h69
  let m70 := writeAdvanced base 69 m69 .x12 (ShellSockaddr.resultLength state.request.address)
  have l70 : Live p s base m70 70 := l69.written .x12 _ rfl rfl
  change Prefix p base stop state m69 [event base 69 (some ((state.frame+192#64),8))] m70 at h69
  have h70 := op70 b l70
  let m71 := writeAdvanced base 70 m70 .x17 (200#64)
  have l71 : Live p s base m71 71 := l70.written .x17 _ rfl rfl
  change Prefix p base stop state m70 [event base 70] m71 at h70
  have r71_2 : m71.regs.get? .x2 = some (state.frame) := by
    simp (disch := decide) only [m71,m70,m69,m68,m67,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in22]
  have r71_9 : m71.regs.get? .x9 = some (state.ctx) := by
    simp (disch := decide) only [m71,m70,m69,m68,m67,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in22]
  have r71_18 : m71.regs.get? .x18 = some (state.input) := by
    simp (disch := decide) only [m71,m70,m69,m68,m67,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in22]
  have r71_19 : m71.regs.get? .x19 = some (state.result) := by
    simp (disch := decide) only [m71,m70,m69,m68,m67,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in22]
  have r71_22 : m71.regs.get? .x22 = some (fd) := by
    simp (disch := decide) only [m71,m70,m69,m68,m67,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in22]
  have r71_10 : m71.regs.get? .x10 = some (fd) := by
    simp (disch := decide) only [m71,m70,m69,m68,m67,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in22]
  have r71_11 : m71.regs.get? .x11 = some ((state.frame + 64#64)) := by
    simp (disch := decide) only [m71,m70,m69,m68,m67,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in22]
  have r71_12 : m71.regs.get? .x12 = some (ShellSockaddr.resultLength state.request.address) := by
    simp (disch := decide) only [m71,m70,m69,m68,m67,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in22]
  have r71_17 : m71.regs.get? .x17 = some (200#64) := by
    simp (disch := decide) only [m71,m70,m69,m68,m67,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in22]
  exact ⟨m71,h67.append (h68.append (h69.append (h70))),l71,r71_2,r71_9,r71_18,r71_19,r71_22,r71_10,r71_11,r71_12,r71_17,rfl⟩

end Libp2p.ShellBind.RISCV64
