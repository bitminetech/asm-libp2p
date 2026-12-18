import Proofs.ShellBindRISCV64Memory
namespace Libp2p.ShellBind.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers patchWord)
set_option maxRecDepth 19000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

variable {p : Placement} {s t v u : Machine} {base stop : Address} {state : Args}



theorem doSendBuf (b : Boundary p s base state stop) (live : Live p s base t 54)
    {fd : Address}
    (in2 : t.regs.get? .x2 = some (state.frame))
    (in9 : t.regs.get? .x9 = some (state.ctx))
    (in18 : t.regs.get? .x18 = some (state.input))
    (in19 : t.regs.get? .x19 = some (state.result))
    (in22 : t.regs.get? .x22 = some (fd))
    : ∃ u, Prefix p base stop state t ([event base 54,event base 55,event base 56,event base 57,event base 58 (some ((state.frame+200#64),8)),event base 59,event base 60,event base 61]) u ∧
      Live p s base u 62 ∧
      u.regs.get? .x2 = some (state.frame) ∧
      u.regs.get? .x9 = some (state.ctx) ∧
      u.regs.get? .x18 = some (state.input) ∧
      u.regs.get? .x19 = some (state.result) ∧
      u.regs.get? .x22 = some (fd) ∧
      u.regs.get? .x10 = some (fd) ∧
      u.regs.get? .x11 = some (1#64) ∧
      u.regs.get? .x12 = some (7#64) ∧
      u.regs.get? .x13 = some ((state.frame + 200#64)) ∧
      u.regs.get? .x14 = some (4#64) ∧
      u.regs.get? .x17 = some (208#64) ∧
      u.mem = (store p t (state.frame+200#64) (4194304#64)).mem := by
  let m54 := t
  have l54 : Live p s base m54 54 := live
  have r54_22 : m54.regs.get? .x22 = some (fd) := by
    simp (disch := decide) only [m54,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in22]
  have h54 := op54 b l54 r54_22
  rw [BitVec.zero_add] at h54
  let m55 := writeAdvanced base 54 m54 .x10 (fd)
  have l55 : Live p s base m55 55 := l54.written .x10 _ rfl rfl
  change Prefix p base stop state m54 [event base 54] m55 at h54
  have h55 := op55 b l55
  let m56 := writeAdvanced base 55 m55 .x11 (1#64)
  have l56 : Live p s base m56 56 := l55.written .x11 _ rfl rfl
  change Prefix p base stop state m55 [event base 55] m56 at h55
  have h56 := op56 b l56
  let m57 := writeAdvanced base 56 m56 .x12 (7#64)
  have l57 : Live p s base m57 57 := l56.written .x12 _ rfl rfl
  change Prefix p base stop state m56 [event base 56] m57 at h56
  have h57 := op57 b l57
  let m58 := writeAdvanced base 57 m57 .x5 (4194304#64)
  have l58 : Live p s base m58 58 := l57.written .x5 _ rfl rfl
  change Prefix p base stop state m57 [event base 57] m58 at h57
  have r58_2 : m58.regs.get? .x2 = some (state.frame) := by
    simp (disch := decide) only [m58,m57,m56,m55,m54,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in22]
  have r58_5 : m58.regs.get? .x5 = some (4194304#64) := by
    simp (disch := decide) only [m58,m57,m56,m55,m54,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in22]
  have slot58 : Slot state (state.frame+200#64) := (scratch b 200 (by decide) (by decide))
  have h58 := store_prefix b slot58 58 l58 (word := 4194304#64) (ptr := state.frame)
    (.Regidx 5) (.Regidx 2) 200 rfl rfl
    (fun u regs => reg2 u _ (prep_read r58_2 regs (by decide)))
    (fun u regs => reg5 u _ (prep_read r58_5 regs (by decide)))
  rw [observe58 _ _ _ r58_2] at h58
  let m59 := stored 58 base (p.physical (state.frame+200#64)) (4194304#64) m58
  have l59 : Live p s base m59 59 := l58.stored_next b slot58 _ rfl
  have mem58 := stored_memory (p:=p) (t:=m58) 58 base (state.frame+200#64) (4194304#64) (show m58.mem = t.mem from rfl)
  have r59_2 : m59.regs.get? .x2 = some (state.frame) := by
    simp (disch := decide) only [m59,m58,m57,m56,m55,m54,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in22]
  have h59 := op59 b l59 r59_2
  let m60 := writeAdvanced base 59 m59 .x13 ((state.frame + 200#64))
  have l60 : Live p s base m60 60 := l59.written .x13 _ rfl rfl
  change Prefix p base stop state m59 [event base 59] m60 at h59
  have h60 := op60 b l60
  let m61 := writeAdvanced base 60 m60 .x14 (4#64)
  have l61 : Live p s base m61 61 := l60.written .x14 _ rfl rfl
  change Prefix p base stop state m60 [event base 60] m61 at h60
  have h61 := op61 b l61
  let m62 := writeAdvanced base 61 m61 .x17 (208#64)
  have l62 : Live p s base m62 62 := l61.written .x17 _ rfl rfl
  change Prefix p base stop state m61 [event base 61] m62 at h61
  have r62_2 : m62.regs.get? .x2 = some (state.frame) := by
    simp (disch := decide) only [m62,m61,m60,m59,m58,m57,m56,m55,m54,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in22]
  have r62_9 : m62.regs.get? .x9 = some (state.ctx) := by
    simp (disch := decide) only [m62,m61,m60,m59,m58,m57,m56,m55,m54,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in22]
  have r62_18 : m62.regs.get? .x18 = some (state.input) := by
    simp (disch := decide) only [m62,m61,m60,m59,m58,m57,m56,m55,m54,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in22]
  have r62_19 : m62.regs.get? .x19 = some (state.result) := by
    simp (disch := decide) only [m62,m61,m60,m59,m58,m57,m56,m55,m54,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in22]
  have r62_22 : m62.regs.get? .x22 = some (fd) := by
    simp (disch := decide) only [m62,m61,m60,m59,m58,m57,m56,m55,m54,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in22]
  have r62_10 : m62.regs.get? .x10 = some (fd) := by
    simp (disch := decide) only [m62,m61,m60,m59,m58,m57,m56,m55,m54,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in22]
  have r62_11 : m62.regs.get? .x11 = some (1#64) := by
    simp (disch := decide) only [m62,m61,m60,m59,m58,m57,m56,m55,m54,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in22]
  have r62_12 : m62.regs.get? .x12 = some (7#64) := by
    simp (disch := decide) only [m62,m61,m60,m59,m58,m57,m56,m55,m54,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in22]
  have r62_13 : m62.regs.get? .x13 = some ((state.frame + 200#64)) := by
    simp (disch := decide) only [m62,m61,m60,m59,m58,m57,m56,m55,m54,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in22]
  have r62_14 : m62.regs.get? .x14 = some (4#64) := by
    simp (disch := decide) only [m62,m61,m60,m59,m58,m57,m56,m55,m54,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in22]
  have r62_17 : m62.regs.get? .x17 = some (208#64) := by
    simp (disch := decide) only [m62,m61,m60,m59,m58,m57,m56,m55,m54,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in22]
  exact ⟨m62,h54.append (h55.append (h56.append (h57.append (h58.append (h59.append (h60.append (h61))))))),l62,r62_2,r62_9,r62_18,r62_19,r62_22,r62_10,r62_11,r62_12,r62_13,r62_14,r62_17,mem58⟩

end Libp2p.ShellBind.RISCV64
