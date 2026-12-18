import Proofs.ShellBindRISCV64Memory
namespace Libp2p.ShellBind.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers patchWord)
set_option maxRecDepth 19000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

variable {p : Placement} {s t v u : Machine} {base stop : Address} {state : Args}



theorem doCapacity (b : Boundary p s base state stop) (live : Live p s base t 17)
    (in2 : t.regs.get? .x2 = some (state.frame))
    (in9 : t.regs.get? .x9 = some (state.ctx))
    (in18 : t.regs.get? .x18 = some (state.input))
    (in19 : t.regs.get? .x19 = some (state.result))
    (val17 : mappedBytes (p.view t) (state.ctx+96#64) 8 = word state.request.count)
    : ∃ u, Prefix p base stop state t ([event base 17 (some ((state.ctx+96#64),8)),event base 18,event base 19]) u ∧
      Live p s base u 20 ∧
      u.regs.get? .x2 = some (state.frame) ∧
      u.regs.get? .x9 = some (state.ctx) ∧
      u.regs.get? .x18 = some (state.input) ∧
      u.regs.get? .x19 = some (state.result) ∧
      u.regs.get? .x5 = some (word state.request.count) ∧
      u.regs.get? .x6 = some (4#64) ∧
      u.regs.get? .x21 = some (22#64) ∧
      u.mem = t.mem := by
  let m17 := t
  have l17 : Live p s base m17 17 := live
  have r17_9 : m17.regs.get? .x9 = some (state.ctx) := by
    simp (disch := decide) only [m17,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19]
  have h17 := field_prefix b l17.stable l17.image 17 l17.pc
    (ptr := state.ctx) (address := (state.ctx+96#64)) (.Regidx 5) (.Regidx 9) 96 rfl rfl
    (loan := (.wordAt (entrySlot b 96 (by decide) (by decide)))) (entrySlot b 96 (by decide) (by decide)).aligned
    (fun u regs => reg9 u _ (prep_read r17_9 regs (by decide))) .x5 rfl (by decide) put5
  have v17 : mappedBytes (p.view m17) (state.ctx+96#64) 8 = word state.request.count := val17
  rw [v17, observe17 _ _ _ r17_9] at h17
  let m18 := writeAdvanced base 17 m17 .x5 (word state.request.count)
  have l18 : Live p s base m18 18 := l17.written .x5 _ rfl rfl
  change Prefix p base stop state m17 [event base 17 (some ((state.ctx+96#64),8))] m18 at h17
  have h18 := op18 b l18
  let m19 := writeAdvanced base 18 m18 .x21 (22#64)
  have l19 : Live p s base m19 19 := l18.written .x21 _ rfl rfl
  change Prefix p base stop state m18 [event base 18] m19 at h18
  have h19 := op19 b l19
  let m20 := writeAdvanced base 19 m19 .x6 (4#64)
  have l20 : Live p s base m20 20 := l19.written .x6 _ rfl rfl
  change Prefix p base stop state m19 [event base 19] m20 at h19
  have r20_2 : m20.regs.get? .x2 = some (state.frame) := by
    simp (disch := decide) only [m20,m19,m18,m17,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19]
  have r20_9 : m20.regs.get? .x9 = some (state.ctx) := by
    simp (disch := decide) only [m20,m19,m18,m17,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19]
  have r20_18 : m20.regs.get? .x18 = some (state.input) := by
    simp (disch := decide) only [m20,m19,m18,m17,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19]
  have r20_19 : m20.regs.get? .x19 = some (state.result) := by
    simp (disch := decide) only [m20,m19,m18,m17,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19]
  have r20_5 : m20.regs.get? .x5 = some (word state.request.count) := by
    simp (disch := decide) only [m20,m19,m18,m17,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19]
  have r20_6 : m20.regs.get? .x6 = some (4#64) := by
    simp (disch := decide) only [m20,m19,m18,m17,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19]
  have r20_21 : m20.regs.get? .x21 = some (22#64) := by
    simp (disch := decide) only [m20,m19,m18,m17,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19]
  exact ⟨m20,h17.append (h18.append (h19)),l20,r20_2,r20_9,r20_18,r20_19,r20_5,r20_6,r20_21,rfl⟩

end Libp2p.ShellBind.RISCV64
