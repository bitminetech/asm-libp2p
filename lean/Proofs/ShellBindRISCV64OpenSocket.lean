import Proofs.ShellBindRISCV64Memory
namespace Libp2p.ShellBind.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers patchWord)
set_option maxRecDepth 19000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

variable {p : Placement} {s t v u : Machine} {base stop : Address} {state : Args}



theorem doOpenSocket (b : Boundary p s base state stop) (live : Live p s base t 26)
    {dom : Address}
    (in2 : t.regs.get? .x2 = some (state.frame))
    (in9 : t.regs.get? .x9 = some (state.ctx))
    (in18 : t.regs.get? .x18 = some (state.input))
    (in19 : t.regs.get? .x19 = some (state.result))
    (in10 : t.regs.get? .x10 = some (dom))
    : ∃ u, Prefix p base stop state t ([event base 26,event base 27,event base 28,event base 29,event base 30]) u ∧
      Live p s base u 31 ∧
      u.regs.get? .x2 = some (state.frame) ∧
      u.regs.get? .x9 = some (state.ctx) ∧
      u.regs.get? .x18 = some (state.input) ∧
      u.regs.get? .x19 = some (state.result) ∧
      u.regs.get? .x20 = some (dom) ∧
      u.regs.get? .x10 = some (dom) ∧
      u.regs.get? .x11 = some ((528384#64 + 18446744073709549570#64)) ∧
      u.regs.get? .x12 = some (0#64) ∧
      u.regs.get? .x17 = some (198#64) ∧
      u.mem = t.mem := by
  let m26 := t
  have l26 : Live p s base m26 26 := live
  have r26_10 : m26.regs.get? .x10 = some (dom) := by
    simp (disch := decide) only [m26,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in10]
  have h26 := op26 b l26 r26_10
  rw [BitVec.zero_add] at h26
  let m27 := writeAdvanced base 26 m26 .x20 (dom)
  have l27 : Live p s base m27 27 := l26.written .x20 _ rfl rfl
  change Prefix p base stop state m26 [event base 26] m27 at h26
  have h27 := op27 b l27
  let m28 := writeAdvanced base 27 m27 .x11 (528384#64)
  have l28 : Live p s base m28 28 := l27.written .x11 _ rfl rfl
  change Prefix p base stop state m27 [event base 27] m28 at h27
  have r28_11 : m28.regs.get? .x11 = some (528384#64) := by
    simp (disch := decide) only [m28,m27,m26,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in10]
  have h28 := op28 b l28 r28_11
  let m29 := writeAdvanced base 28 m28 .x11 ((528384#64 + 18446744073709549570#64))
  have l29 : Live p s base m29 29 := l28.written .x11 _ rfl rfl
  change Prefix p base stop state m28 [event base 28] m29 at h28
  have h29 := op29 b l29
  let m30 := writeAdvanced base 29 m29 .x12 (0#64)
  have l30 : Live p s base m30 30 := l29.written .x12 _ rfl rfl
  change Prefix p base stop state m29 [event base 29] m30 at h29
  have h30 := op30 b l30
  let m31 := writeAdvanced base 30 m30 .x17 (198#64)
  have l31 : Live p s base m31 31 := l30.written .x17 _ rfl rfl
  change Prefix p base stop state m30 [event base 30] m31 at h30
  have r31_2 : m31.regs.get? .x2 = some (state.frame) := by
    simp (disch := decide) only [m31,m30,m29,m28,m27,m26,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in10]
  have r31_9 : m31.regs.get? .x9 = some (state.ctx) := by
    simp (disch := decide) only [m31,m30,m29,m28,m27,m26,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in10]
  have r31_18 : m31.regs.get? .x18 = some (state.input) := by
    simp (disch := decide) only [m31,m30,m29,m28,m27,m26,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in10]
  have r31_19 : m31.regs.get? .x19 = some (state.result) := by
    simp (disch := decide) only [m31,m30,m29,m28,m27,m26,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in10]
  have r31_20 : m31.regs.get? .x20 = some (dom) := by
    simp (disch := decide) only [m31,m30,m29,m28,m27,m26,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in10]
  have r31_10 : m31.regs.get? .x10 = some (dom) := by
    simp (disch := decide) only [m31,m30,m29,m28,m27,m26,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in10]
  have r31_11 : m31.regs.get? .x11 = some ((528384#64 + 18446744073709549570#64)) := by
    simp (disch := decide) only [m31,m30,m29,m28,m27,m26,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in10]
  have r31_12 : m31.regs.get? .x12 = some (0#64) := by
    simp (disch := decide) only [m31,m30,m29,m28,m27,m26,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in10]
  have r31_17 : m31.regs.get? .x17 = some (198#64) := by
    simp (disch := decide) only [m31,m30,m29,m28,m27,m26,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in10]
  exact ⟨m31,h26.append (h27.append (h28.append (h29.append (h30)))),l31,r31_2,r31_9,r31_18,r31_19,r31_20,r31_10,r31_11,r31_12,r31_17,rfl⟩

end Libp2p.ShellBind.RISCV64
