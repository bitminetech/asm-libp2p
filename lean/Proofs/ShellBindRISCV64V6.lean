import Proofs.ShellBindRISCV64Memory
namespace Libp2p.ShellBind.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers patchWord)
set_option maxRecDepth 19000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

variable {p : Placement} {s t v u : Machine} {base stop : Address} {state : Args}



theorem doV6 (b : Boundary p s base state stop) (live : Live p s base t 36)
    {fd : Address}
    (in2 : t.regs.get? .x2 = some (state.frame))
    (in9 : t.regs.get? .x9 = some (state.ctx))
    (in18 : t.regs.get? .x18 = some (state.input))
    (in19 : t.regs.get? .x19 = some (state.result))
    (in22 : t.regs.get? .x22 = some (fd))
    : ∃ u, Prefix p base stop state t ([event base 36,event base 37,event base 38,event base 39,event base 40 (some ((state.frame+200#64),8)),event base 41,event base 42,event base 43]) u ∧
      Live p s base u 44 ∧
      u.regs.get? .x2 = some (state.frame) ∧
      u.regs.get? .x9 = some (state.ctx) ∧
      u.regs.get? .x18 = some (state.input) ∧
      u.regs.get? .x19 = some (state.result) ∧
      u.regs.get? .x22 = some (fd) ∧
      u.regs.get? .x10 = some (fd) ∧
      u.regs.get? .x11 = some (41#64) ∧
      u.regs.get? .x12 = some (26#64) ∧
      u.regs.get? .x13 = some ((state.frame + 200#64)) ∧
      u.regs.get? .x14 = some (4#64) ∧
      u.regs.get? .x17 = some (208#64) ∧
      u.mem = (store p t (state.frame+200#64) (1#64)).mem := by
  let m36 := t
  have l36 : Live p s base m36 36 := live
  have r36_22 : m36.regs.get? .x22 = some (fd) := by
    simp (disch := decide) only [m36,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in22]
  have h36 := op36 b l36 r36_22
  rw [BitVec.zero_add] at h36
  let m37 := writeAdvanced base 36 m36 .x10 (fd)
  have l37 : Live p s base m37 37 := l36.written .x10 _ rfl rfl
  change Prefix p base stop state m36 [event base 36] m37 at h36
  have h37 := op37 b l37
  let m38 := writeAdvanced base 37 m37 .x11 (41#64)
  have l38 : Live p s base m38 38 := l37.written .x11 _ rfl rfl
  change Prefix p base stop state m37 [event base 37] m38 at h37
  have h38 := op38 b l38
  let m39 := writeAdvanced base 38 m38 .x12 (26#64)
  have l39 : Live p s base m39 39 := l38.written .x12 _ rfl rfl
  change Prefix p base stop state m38 [event base 38] m39 at h38
  have h39 := op39 b l39
  let m40 := writeAdvanced base 39 m39 .x5 (1#64)
  have l40 : Live p s base m40 40 := l39.written .x5 _ rfl rfl
  change Prefix p base stop state m39 [event base 39] m40 at h39
  have r40_2 : m40.regs.get? .x2 = some (state.frame) := by
    simp (disch := decide) only [m40,m39,m38,m37,m36,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in22]
  have r40_5 : m40.regs.get? .x5 = some (1#64) := by
    simp (disch := decide) only [m40,m39,m38,m37,m36,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in22]
  have slot40 : Slot state (state.frame+200#64) := (scratch b 200 (by decide) (by decide))
  have h40 := store_prefix b slot40 40 l40 (word := 1#64) (ptr := state.frame)
    (.Regidx 5) (.Regidx 2) 200 rfl rfl
    (fun u regs => reg2 u _ (prep_read r40_2 regs (by decide)))
    (fun u regs => reg5 u _ (prep_read r40_5 regs (by decide)))
  rw [observe40 _ _ _ r40_2] at h40
  let m41 := stored 40 base (p.physical (state.frame+200#64)) (1#64) m40
  have l41 : Live p s base m41 41 := l40.stored_next b slot40 _ rfl
  have mem40 := stored_memory (p:=p) (t:=m40) 40 base (state.frame+200#64) (1#64) (show m40.mem = t.mem from rfl)
  have r41_2 : m41.regs.get? .x2 = some (state.frame) := by
    simp (disch := decide) only [m41,m40,m39,m38,m37,m36,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in22]
  have h41 := op41 b l41 r41_2
  let m42 := writeAdvanced base 41 m41 .x13 ((state.frame + 200#64))
  have l42 : Live p s base m42 42 := l41.written .x13 _ rfl rfl
  change Prefix p base stop state m41 [event base 41] m42 at h41
  have h42 := op42 b l42
  let m43 := writeAdvanced base 42 m42 .x14 (4#64)
  have l43 : Live p s base m43 43 := l42.written .x14 _ rfl rfl
  change Prefix p base stop state m42 [event base 42] m43 at h42
  have h43 := op43 b l43
  let m44 := writeAdvanced base 43 m43 .x17 (208#64)
  have l44 : Live p s base m44 44 := l43.written .x17 _ rfl rfl
  change Prefix p base stop state m43 [event base 43] m44 at h43
  have r44_2 : m44.regs.get? .x2 = some (state.frame) := by
    simp (disch := decide) only [m44,m43,m42,m41,m40,m39,m38,m37,m36,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in22]
  have r44_9 : m44.regs.get? .x9 = some (state.ctx) := by
    simp (disch := decide) only [m44,m43,m42,m41,m40,m39,m38,m37,m36,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in22]
  have r44_18 : m44.regs.get? .x18 = some (state.input) := by
    simp (disch := decide) only [m44,m43,m42,m41,m40,m39,m38,m37,m36,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in22]
  have r44_19 : m44.regs.get? .x19 = some (state.result) := by
    simp (disch := decide) only [m44,m43,m42,m41,m40,m39,m38,m37,m36,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in22]
  have r44_22 : m44.regs.get? .x22 = some (fd) := by
    simp (disch := decide) only [m44,m43,m42,m41,m40,m39,m38,m37,m36,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in22]
  have r44_10 : m44.regs.get? .x10 = some (fd) := by
    simp (disch := decide) only [m44,m43,m42,m41,m40,m39,m38,m37,m36,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in22]
  have r44_11 : m44.regs.get? .x11 = some (41#64) := by
    simp (disch := decide) only [m44,m43,m42,m41,m40,m39,m38,m37,m36,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in22]
  have r44_12 : m44.regs.get? .x12 = some (26#64) := by
    simp (disch := decide) only [m44,m43,m42,m41,m40,m39,m38,m37,m36,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in22]
  have r44_13 : m44.regs.get? .x13 = some ((state.frame + 200#64)) := by
    simp (disch := decide) only [m44,m43,m42,m41,m40,m39,m38,m37,m36,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in22]
  have r44_14 : m44.regs.get? .x14 = some (4#64) := by
    simp (disch := decide) only [m44,m43,m42,m41,m40,m39,m38,m37,m36,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in22]
  have r44_17 : m44.regs.get? .x17 = some (208#64) := by
    simp (disch := decide) only [m44,m43,m42,m41,m40,m39,m38,m37,m36,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in22]
  exact ⟨m44,h36.append (h37.append (h38.append (h39.append (h40.append (h41.append (h42.append (h43))))))),l44,r44_2,r44_9,r44_18,r44_19,r44_22,r44_10,r44_11,r44_12,r44_13,r44_14,r44_17,mem40⟩

end Libp2p.ShellBind.RISCV64
