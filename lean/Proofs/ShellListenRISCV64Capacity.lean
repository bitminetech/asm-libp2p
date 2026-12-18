import Proofs.ShellListenRISCV64Memory
namespace Libp2p.ShellListen.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers patchWord)
set_option maxRecDepth 19000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

variable {p : Placement} {s t v u : Machine} {base stop : Address} {state : Args}



theorem doCapacity (b : Boundary p s base state stop) (live : Live p s base t 16)
    (in2 : t.regs.get? .x2 = some (state.frame))
    (in9 : t.regs.get? .x9 = some (state.ctx))
    (in18 : t.regs.get? .x18 = some (state.input))
    (in19 : t.regs.get? .x19 = some (state.result))
    (val16 : mappedBytes (p.view t) (state.ctx+32#64) 8 = word state.request.count)
    : ∃ u, Prefix p base stop state t ([event base 16 (some ((state.ctx+32#64),8)),event base 17,event base 18]) u ∧
      Live p s base u 19 ∧
      u.regs.get? .x2 = some (state.frame) ∧
      u.regs.get? .x9 = some (state.ctx) ∧
      u.regs.get? .x18 = some (state.input) ∧
      u.regs.get? .x19 = some (state.result) ∧
      u.regs.get? .x5 = some (word state.request.count) ∧
      u.regs.get? .x6 = some (4#64) ∧
      u.regs.get? .x21 = some (22#64) ∧
      u.mem = t.mem := by
  let m16 := t
  have l16 : Live p s base m16 16 := live
  have r16_9 : m16.regs.get? .x9 = some (state.ctx) := by
    simp (disch := decide) only [m16,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19]
  have h16 := field_prefix b l16.stable l16.image 16 l16.pc
    (ptr := state.ctx) (address := (state.ctx+32#64)) (.Regidx 5) (.Regidx 9) 32 rfl rfl
    (loan := (.wordAt (entrySlot b 32 (by decide) (by decide)))) (entrySlot b 32 (by decide) (by decide)).aligned
    (fun u regs => reg9 u _ (prep_read r16_9 regs (by decide))) .x5 rfl (by decide) put5
  have v16 : mappedBytes (p.view m16) (state.ctx+32#64) 8 = word state.request.count := val16
  rw [v16, observe16 _ _ _ r16_9] at h16
  let m17 := writeAdvanced base 16 m16 .x5 (word state.request.count)
  have l17 : Live p s base m17 17 := l16.written .x5 _ rfl rfl
  change Prefix p base stop state m16 [event base 16 (some ((state.ctx+32#64),8))] m17 at h16
  have h17 := op17 b l17
  let m18 := writeAdvanced base 17 m17 .x21 (22#64)
  have l18 : Live p s base m18 18 := l17.written .x21 _ rfl rfl
  change Prefix p base stop state m17 [event base 17] m18 at h17
  have h18 := op18 b l18
  let m19 := writeAdvanced base 18 m18 .x6 (4#64)
  have l19 : Live p s base m19 19 := l18.written .x6 _ rfl rfl
  change Prefix p base stop state m18 [event base 18] m19 at h18
  have r19_2 : m19.regs.get? .x2 = some (state.frame) := by
    simp (disch := decide) only [m19,m18,m17,m16,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19]
  have r19_9 : m19.regs.get? .x9 = some (state.ctx) := by
    simp (disch := decide) only [m19,m18,m17,m16,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19]
  have r19_18 : m19.regs.get? .x18 = some (state.input) := by
    simp (disch := decide) only [m19,m18,m17,m16,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19]
  have r19_19 : m19.regs.get? .x19 = some (state.result) := by
    simp (disch := decide) only [m19,m18,m17,m16,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19]
  have r19_5 : m19.regs.get? .x5 = some (word state.request.count) := by
    simp (disch := decide) only [m19,m18,m17,m16,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19]
  have r19_6 : m19.regs.get? .x6 = some (4#64) := by
    simp (disch := decide) only [m19,m18,m17,m16,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19]
  have r19_21 : m19.regs.get? .x21 = some (22#64) := by
    simp (disch := decide) only [m19,m18,m17,m16,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19]
  exact ⟨m19,h16.append (h17.append (h18)),l19,r19_2,r19_9,r19_18,r19_19,r19_5,r19_6,r19_21,rfl⟩

end Libp2p.ShellListen.RISCV64
