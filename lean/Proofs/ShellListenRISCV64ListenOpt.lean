import Proofs.ShellListenRISCV64Memory
namespace Libp2p.ShellListen.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers patchWord)
set_option maxRecDepth 19000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

variable {p : Placement} {s t v u : Machine} {base stop : Address} {state : Args}



theorem doListenOpt (b : Boundary p s base state stop) (live : Live p s base t 33)
    {fd dom : Address}
    (in2 : t.regs.get? .x2 = some (state.frame))
    (in9 : t.regs.get? .x9 = some (state.ctx))
    (in18 : t.regs.get? .x18 = some (state.input))
    (in19 : t.regs.get? .x19 = some (state.result))
    (in22 : t.regs.get? .x22 = some (fd))
    (in20 : t.regs.get? .x20 = some (dom))
    : ∃ u, Prefix p base stop state t ([event base 33,event base 34,event base 35,event base 36,event base 37 (some ((state.frame+200#64),8)),event base 38,event base 39,event base 40]) u ∧
      Live p s base u 41 ∧
      u.regs.get? .x2 = some (state.frame) ∧
      u.regs.get? .x9 = some (state.ctx) ∧
      u.regs.get? .x18 = some (state.input) ∧
      u.regs.get? .x19 = some (state.result) ∧
      u.regs.get? .x22 = some (fd) ∧
      u.regs.get? .x20 = some (dom) ∧
      u.regs.get? .x10 = some (fd) ∧
      u.regs.get? .x11 = some (1#64) ∧
      u.regs.get? .x12 = some (2#64) ∧
      u.regs.get? .x13 = some ((state.frame + 200#64)) ∧
      u.regs.get? .x14 = some (4#64) ∧
      u.regs.get? .x17 = some (208#64) ∧
      u.mem = (store p t (state.frame+200#64) (1#64)).mem := by
  let m33 := t
  have l33 : Live p s base m33 33 := live
  have r33_22 : m33.regs.get? .x22 = some (fd) := by
    simp (disch := decide) only [m33,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in22,in20]
  have h33 := op33 b l33 r33_22
  rw [BitVec.zero_add] at h33
  let m34 := writeAdvanced base 33 m33 .x10 (fd)
  have l34 : Live p s base m34 34 := l33.written .x10 _ rfl rfl
  change Prefix p base stop state m33 [event base 33] m34 at h33
  have h34 := op34 b l34
  let m35 := writeAdvanced base 34 m34 .x11 (1#64)
  have l35 : Live p s base m35 35 := l34.written .x11 _ rfl rfl
  change Prefix p base stop state m34 [event base 34] m35 at h34
  have h35 := op35 b l35
  let m36 := writeAdvanced base 35 m35 .x12 (2#64)
  have l36 : Live p s base m36 36 := l35.written .x12 _ rfl rfl
  change Prefix p base stop state m35 [event base 35] m36 at h35
  have h36 := op36 b l36
  let m37 := writeAdvanced base 36 m36 .x5 (1#64)
  have l37 : Live p s base m37 37 := l36.written .x5 _ rfl rfl
  change Prefix p base stop state m36 [event base 36] m37 at h36
  have r37_2 : m37.regs.get? .x2 = some (state.frame) := by
    simp (disch := decide) only [m37,m36,m35,m34,m33,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in22,in20]
  have r37_5 : m37.regs.get? .x5 = some (1#64) := by
    simp (disch := decide) only [m37,m36,m35,m34,m33,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in22,in20]
  have slot37 : Slot state (state.frame+200#64) := (scratch b 200 (by decide) (by decide))
  have h37 := store_prefix b slot37 37 l37 (word := 1#64) (ptr := state.frame)
    (.Regidx 5) (.Regidx 2) 200 rfl rfl
    (fun u regs => reg2 u _ (prep_read r37_2 regs (by decide)))
    (fun u regs => reg5 u _ (prep_read r37_5 regs (by decide)))
  rw [observe37 _ _ _ r37_2] at h37
  let m38 := stored 37 base (p.physical (state.frame+200#64)) (1#64) m37
  have l38 : Live p s base m38 38 := l37.stored_next b slot37 _ rfl
  have mem37 := stored_memory (p:=p) (t:=m37) 37 base (state.frame+200#64) (1#64) (show m37.mem = t.mem from rfl)
  have r38_2 : m38.regs.get? .x2 = some (state.frame) := by
    simp (disch := decide) only [m38,m37,m36,m35,m34,m33,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in22,in20]
  have h38 := op38 b l38 r38_2
  let m39 := writeAdvanced base 38 m38 .x13 ((state.frame + 200#64))
  have l39 : Live p s base m39 39 := l38.written .x13 _ rfl rfl
  change Prefix p base stop state m38 [event base 38] m39 at h38
  have h39 := op39 b l39
  let m40 := writeAdvanced base 39 m39 .x14 (4#64)
  have l40 : Live p s base m40 40 := l39.written .x14 _ rfl rfl
  change Prefix p base stop state m39 [event base 39] m40 at h39
  have h40 := op40 b l40
  let m41 := writeAdvanced base 40 m40 .x17 (208#64)
  have l41 : Live p s base m41 41 := l40.written .x17 _ rfl rfl
  change Prefix p base stop state m40 [event base 40] m41 at h40
  have r41_2 : m41.regs.get? .x2 = some (state.frame) := by
    simp (disch := decide) only [m41,m40,m39,m38,m37,m36,m35,m34,m33,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in22,in20]
  have r41_9 : m41.regs.get? .x9 = some (state.ctx) := by
    simp (disch := decide) only [m41,m40,m39,m38,m37,m36,m35,m34,m33,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in22,in20]
  have r41_18 : m41.regs.get? .x18 = some (state.input) := by
    simp (disch := decide) only [m41,m40,m39,m38,m37,m36,m35,m34,m33,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in22,in20]
  have r41_19 : m41.regs.get? .x19 = some (state.result) := by
    simp (disch := decide) only [m41,m40,m39,m38,m37,m36,m35,m34,m33,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in22,in20]
  have r41_22 : m41.regs.get? .x22 = some (fd) := by
    simp (disch := decide) only [m41,m40,m39,m38,m37,m36,m35,m34,m33,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in22,in20]
  have r41_20 : m41.regs.get? .x20 = some (dom) := by
    simp (disch := decide) only [m41,m40,m39,m38,m37,m36,m35,m34,m33,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in22,in20]
  have r41_10 : m41.regs.get? .x10 = some (fd) := by
    simp (disch := decide) only [m41,m40,m39,m38,m37,m36,m35,m34,m33,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in22,in20]
  have r41_11 : m41.regs.get? .x11 = some (1#64) := by
    simp (disch := decide) only [m41,m40,m39,m38,m37,m36,m35,m34,m33,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in22,in20]
  have r41_12 : m41.regs.get? .x12 = some (2#64) := by
    simp (disch := decide) only [m41,m40,m39,m38,m37,m36,m35,m34,m33,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in22,in20]
  have r41_13 : m41.regs.get? .x13 = some ((state.frame + 200#64)) := by
    simp (disch := decide) only [m41,m40,m39,m38,m37,m36,m35,m34,m33,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in22,in20]
  have r41_14 : m41.regs.get? .x14 = some (4#64) := by
    simp (disch := decide) only [m41,m40,m39,m38,m37,m36,m35,m34,m33,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in22,in20]
  have r41_17 : m41.regs.get? .x17 = some (208#64) := by
    simp (disch := decide) only [m41,m40,m39,m38,m37,m36,m35,m34,m33,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in22,in20]
  exact ⟨m41,h33.append (h34.append (h35.append (h36.append (h37.append (h38.append (h39.append (h40))))))),l41,r41_2,r41_9,r41_18,r41_19,r41_22,r41_20,r41_10,r41_11,r41_12,r41_13,r41_14,r41_17,mem37⟩

end Libp2p.ShellListen.RISCV64
