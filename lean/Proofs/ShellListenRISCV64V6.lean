import Proofs.ShellListenRISCV64Memory
namespace Libp2p.ShellListen.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers patchWord)
set_option maxRecDepth 19000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

variable {p : Placement} {s t v u : Machine} {base stop : Address} {state : Args}



theorem doV6 (b : Boundary p s base state stop) (live : Live p s base t 44)
    {fd : Address}
    (in2 : t.regs.get? .x2 = some (state.frame))
    (in9 : t.regs.get? .x9 = some (state.ctx))
    (in18 : t.regs.get? .x18 = some (state.input))
    (in19 : t.regs.get? .x19 = some (state.result))
    (in22 : t.regs.get? .x22 = some (fd))
    : ∃ u, Prefix p base stop state t ([event base 44,event base 45,event base 46,event base 47,event base 48 (some ((state.frame+200#64),8)),event base 49,event base 50,event base 51]) u ∧
      Live p s base u 52 ∧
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
  let m44 := t
  have l44 : Live p s base m44 44 := live
  have r44_22 : m44.regs.get? .x22 = some (fd) := by
    simp (disch := decide) only [m44,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in22]
  have h44 := op44 b l44 r44_22
  rw [BitVec.zero_add] at h44
  let m45 := writeAdvanced base 44 m44 .x10 (fd)
  have l45 : Live p s base m45 45 := l44.written .x10 _ rfl rfl
  change Prefix p base stop state m44 [event base 44] m45 at h44
  have h45 := op45 b l45
  let m46 := writeAdvanced base 45 m45 .x11 (41#64)
  have l46 : Live p s base m46 46 := l45.written .x11 _ rfl rfl
  change Prefix p base stop state m45 [event base 45] m46 at h45
  have h46 := op46 b l46
  let m47 := writeAdvanced base 46 m46 .x12 (26#64)
  have l47 : Live p s base m47 47 := l46.written .x12 _ rfl rfl
  change Prefix p base stop state m46 [event base 46] m47 at h46
  have h47 := op47 b l47
  let m48 := writeAdvanced base 47 m47 .x5 (1#64)
  have l48 : Live p s base m48 48 := l47.written .x5 _ rfl rfl
  change Prefix p base stop state m47 [event base 47] m48 at h47
  have r48_2 : m48.regs.get? .x2 = some (state.frame) := by
    simp (disch := decide) only [m48,m47,m46,m45,m44,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in22]
  have r48_5 : m48.regs.get? .x5 = some (1#64) := by
    simp (disch := decide) only [m48,m47,m46,m45,m44,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in22]
  have slot48 : Slot state (state.frame+200#64) := (scratch b 200 (by decide) (by decide))
  have h48 := store_prefix b slot48 48 l48 (word := 1#64) (ptr := state.frame)
    (.Regidx 5) (.Regidx 2) 200 rfl rfl
    (fun u regs => reg2 u _ (prep_read r48_2 regs (by decide)))
    (fun u regs => reg5 u _ (prep_read r48_5 regs (by decide)))
  rw [observe48 _ _ _ r48_2] at h48
  let m49 := stored 48 base (p.physical (state.frame+200#64)) (1#64) m48
  have l49 : Live p s base m49 49 := l48.stored_next b slot48 _ rfl
  have mem48 := stored_memory (p:=p) (t:=m48) 48 base (state.frame+200#64) (1#64) (show m48.mem = t.mem from rfl)
  have r49_2 : m49.regs.get? .x2 = some (state.frame) := by
    simp (disch := decide) only [m49,m48,m47,m46,m45,m44,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in22]
  have h49 := op49 b l49 r49_2
  let m50 := writeAdvanced base 49 m49 .x13 ((state.frame + 200#64))
  have l50 : Live p s base m50 50 := l49.written .x13 _ rfl rfl
  change Prefix p base stop state m49 [event base 49] m50 at h49
  have h50 := op50 b l50
  let m51 := writeAdvanced base 50 m50 .x14 (4#64)
  have l51 : Live p s base m51 51 := l50.written .x14 _ rfl rfl
  change Prefix p base stop state m50 [event base 50] m51 at h50
  have h51 := op51 b l51
  let m52 := writeAdvanced base 51 m51 .x17 (208#64)
  have l52 : Live p s base m52 52 := l51.written .x17 _ rfl rfl
  change Prefix p base stop state m51 [event base 51] m52 at h51
  have r52_2 : m52.regs.get? .x2 = some (state.frame) := by
    simp (disch := decide) only [m52,m51,m50,m49,m48,m47,m46,m45,m44,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in22]
  have r52_9 : m52.regs.get? .x9 = some (state.ctx) := by
    simp (disch := decide) only [m52,m51,m50,m49,m48,m47,m46,m45,m44,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in22]
  have r52_18 : m52.regs.get? .x18 = some (state.input) := by
    simp (disch := decide) only [m52,m51,m50,m49,m48,m47,m46,m45,m44,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in22]
  have r52_19 : m52.regs.get? .x19 = some (state.result) := by
    simp (disch := decide) only [m52,m51,m50,m49,m48,m47,m46,m45,m44,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in22]
  have r52_22 : m52.regs.get? .x22 = some (fd) := by
    simp (disch := decide) only [m52,m51,m50,m49,m48,m47,m46,m45,m44,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in22]
  have r52_10 : m52.regs.get? .x10 = some (fd) := by
    simp (disch := decide) only [m52,m51,m50,m49,m48,m47,m46,m45,m44,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in22]
  have r52_11 : m52.regs.get? .x11 = some (41#64) := by
    simp (disch := decide) only [m52,m51,m50,m49,m48,m47,m46,m45,m44,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in22]
  have r52_12 : m52.regs.get? .x12 = some (26#64) := by
    simp (disch := decide) only [m52,m51,m50,m49,m48,m47,m46,m45,m44,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in22]
  have r52_13 : m52.regs.get? .x13 = some ((state.frame + 200#64)) := by
    simp (disch := decide) only [m52,m51,m50,m49,m48,m47,m46,m45,m44,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in22]
  have r52_14 : m52.regs.get? .x14 = some (4#64) := by
    simp (disch := decide) only [m52,m51,m50,m49,m48,m47,m46,m45,m44,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in22]
  have r52_17 : m52.regs.get? .x17 = some (208#64) := by
    simp (disch := decide) only [m52,m51,m50,m49,m48,m47,m46,m45,m44,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in22]
  exact ⟨m52,h44.append (h45.append (h46.append (h47.append (h48.append (h49.append (h50.append (h51))))))),l52,r52_2,r52_9,r52_18,r52_19,r52_22,r52_10,r52_11,r52_12,r52_13,r52_14,r52_17,mem48⟩

end Libp2p.ShellListen.RISCV64
