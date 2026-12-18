import Proofs.ShellBindRISCV64Memory
namespace Libp2p.ShellBind.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers patchWord)
set_option maxRecDepth 19000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

variable {p : Placement} {s t v u : Machine} {base stop : Address} {state : Args}



theorem doRecvBuf (b : Boundary p s base state stop) (live : Live p s base t 45)
    {fd : Address}
    (in2 : t.regs.get? .x2 = some (state.frame))
    (in9 : t.regs.get? .x9 = some (state.ctx))
    (in18 : t.regs.get? .x18 = some (state.input))
    (in19 : t.regs.get? .x19 = some (state.result))
    (in22 : t.regs.get? .x22 = some (fd))
    : ∃ u, Prefix p base stop state t ([event base 45,event base 46,event base 47,event base 48,event base 49 (some ((state.frame+200#64),8)),event base 50,event base 51,event base 52]) u ∧
      Live p s base u 53 ∧
      u.regs.get? .x2 = some (state.frame) ∧
      u.regs.get? .x9 = some (state.ctx) ∧
      u.regs.get? .x18 = some (state.input) ∧
      u.regs.get? .x19 = some (state.result) ∧
      u.regs.get? .x22 = some (fd) ∧
      u.regs.get? .x10 = some (fd) ∧
      u.regs.get? .x11 = some (1#64) ∧
      u.regs.get? .x12 = some (8#64) ∧
      u.regs.get? .x13 = some ((state.frame + 200#64)) ∧
      u.regs.get? .x14 = some (4#64) ∧
      u.regs.get? .x17 = some (208#64) ∧
      u.mem = (store p t (state.frame+200#64) (4194304#64)).mem := by
  let m45 := t
  have l45 : Live p s base m45 45 := live
  have r45_22 : m45.regs.get? .x22 = some (fd) := by
    simp (disch := decide) only [m45,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in22]
  have h45 := op45 b l45 r45_22
  rw [BitVec.zero_add] at h45
  let m46 := writeAdvanced base 45 m45 .x10 (fd)
  have l46 : Live p s base m46 46 := l45.written .x10 _ rfl rfl
  change Prefix p base stop state m45 [event base 45] m46 at h45
  have h46 := op46 b l46
  let m47 := writeAdvanced base 46 m46 .x11 (1#64)
  have l47 : Live p s base m47 47 := l46.written .x11 _ rfl rfl
  change Prefix p base stop state m46 [event base 46] m47 at h46
  have h47 := op47 b l47
  let m48 := writeAdvanced base 47 m47 .x12 (8#64)
  have l48 : Live p s base m48 48 := l47.written .x12 _ rfl rfl
  change Prefix p base stop state m47 [event base 47] m48 at h47
  have h48 := op48 b l48
  let m49 := writeAdvanced base 48 m48 .x5 (4194304#64)
  have l49 : Live p s base m49 49 := l48.written .x5 _ rfl rfl
  change Prefix p base stop state m48 [event base 48] m49 at h48
  have r49_2 : m49.regs.get? .x2 = some (state.frame) := by
    simp (disch := decide) only [m49,m48,m47,m46,m45,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in22]
  have r49_5 : m49.regs.get? .x5 = some (4194304#64) := by
    simp (disch := decide) only [m49,m48,m47,m46,m45,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in22]
  have slot49 : Slot state (state.frame+200#64) := (scratch b 200 (by decide) (by decide))
  have h49 := store_prefix b slot49 49 l49 (word := 4194304#64) (ptr := state.frame)
    (.Regidx 5) (.Regidx 2) 200 rfl rfl
    (fun u regs => reg2 u _ (prep_read r49_2 regs (by decide)))
    (fun u regs => reg5 u _ (prep_read r49_5 regs (by decide)))
  rw [observe49 _ _ _ r49_2] at h49
  let m50 := stored 49 base (p.physical (state.frame+200#64)) (4194304#64) m49
  have l50 : Live p s base m50 50 := l49.stored_next b slot49 _ rfl
  have mem49 := stored_memory (p:=p) (t:=m49) 49 base (state.frame+200#64) (4194304#64) (show m49.mem = t.mem from rfl)
  have r50_2 : m50.regs.get? .x2 = some (state.frame) := by
    simp (disch := decide) only [m50,m49,m48,m47,m46,m45,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in22]
  have h50 := op50 b l50 r50_2
  let m51 := writeAdvanced base 50 m50 .x13 ((state.frame + 200#64))
  have l51 : Live p s base m51 51 := l50.written .x13 _ rfl rfl
  change Prefix p base stop state m50 [event base 50] m51 at h50
  have h51 := op51 b l51
  let m52 := writeAdvanced base 51 m51 .x14 (4#64)
  have l52 : Live p s base m52 52 := l51.written .x14 _ rfl rfl
  change Prefix p base stop state m51 [event base 51] m52 at h51
  have h52 := op52 b l52
  let m53 := writeAdvanced base 52 m52 .x17 (208#64)
  have l53 : Live p s base m53 53 := l52.written .x17 _ rfl rfl
  change Prefix p base stop state m52 [event base 52] m53 at h52
  have r53_2 : m53.regs.get? .x2 = some (state.frame) := by
    simp (disch := decide) only [m53,m52,m51,m50,m49,m48,m47,m46,m45,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in22]
  have r53_9 : m53.regs.get? .x9 = some (state.ctx) := by
    simp (disch := decide) only [m53,m52,m51,m50,m49,m48,m47,m46,m45,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in22]
  have r53_18 : m53.regs.get? .x18 = some (state.input) := by
    simp (disch := decide) only [m53,m52,m51,m50,m49,m48,m47,m46,m45,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in22]
  have r53_19 : m53.regs.get? .x19 = some (state.result) := by
    simp (disch := decide) only [m53,m52,m51,m50,m49,m48,m47,m46,m45,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in22]
  have r53_22 : m53.regs.get? .x22 = some (fd) := by
    simp (disch := decide) only [m53,m52,m51,m50,m49,m48,m47,m46,m45,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in22]
  have r53_10 : m53.regs.get? .x10 = some (fd) := by
    simp (disch := decide) only [m53,m52,m51,m50,m49,m48,m47,m46,m45,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in22]
  have r53_11 : m53.regs.get? .x11 = some (1#64) := by
    simp (disch := decide) only [m53,m52,m51,m50,m49,m48,m47,m46,m45,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in22]
  have r53_12 : m53.regs.get? .x12 = some (8#64) := by
    simp (disch := decide) only [m53,m52,m51,m50,m49,m48,m47,m46,m45,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in22]
  have r53_13 : m53.regs.get? .x13 = some ((state.frame + 200#64)) := by
    simp (disch := decide) only [m53,m52,m51,m50,m49,m48,m47,m46,m45,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in22]
  have r53_14 : m53.regs.get? .x14 = some (4#64) := by
    simp (disch := decide) only [m53,m52,m51,m50,m49,m48,m47,m46,m45,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in22]
  have r53_17 : m53.regs.get? .x17 = some (208#64) := by
    simp (disch := decide) only [m53,m52,m51,m50,m49,m48,m47,m46,m45,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in22]
  exact ⟨m53,h45.append (h46.append (h47.append (h48.append (h49.append (h50.append (h51.append (h52))))))),l53,r53_2,r53_9,r53_18,r53_19,r53_22,r53_10,r53_11,r53_12,r53_13,r53_14,r53_17,mem49⟩

end Libp2p.ShellBind.RISCV64
