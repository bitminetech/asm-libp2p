import Proofs.ShellListenRISCV64Memory
namespace Libp2p.ShellListen.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers patchWord)
set_option maxRecDepth 19000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

variable {p : Placement} {s t v u : Machine} {base stop : Address} {state : Args}



theorem doBindSocket (b : Boundary p s base state stop) (live : Live p s base t 57)
    {fd : Address}
    (in2 : t.regs.get? .x2 = some (state.frame))
    (in9 : t.regs.get? .x9 = some (state.ctx))
    (in18 : t.regs.get? .x18 = some (state.input))
    (in19 : t.regs.get? .x19 = some (state.result))
    (in22 : t.regs.get? .x22 = some (fd))
    (val59 : mappedBytes (p.view t) (state.frame+192#64) 8 = ShellSockaddr.resultLength state.request.address)
    : ∃ u, Prefix p base stop state t ([event base 57,event base 58,event base 59 (some ((state.frame+192#64),8)),event base 60]) u ∧
      Live p s base u 61 ∧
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
  let m57 := t
  have l57 : Live p s base m57 57 := live
  have r57_22 : m57.regs.get? .x22 = some (fd) := by
    simp (disch := decide) only [m57,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in22]
  have h57 := op57 b l57 r57_22
  rw [BitVec.add_zero] at h57
  let m58 := writeAdvanced base 57 m57 .x10 (fd)
  have l58 : Live p s base m58 58 := l57.written .x10 _ rfl rfl
  change Prefix p base stop state m57 [event base 57] m58 at h57
  have r58_2 : m58.regs.get? .x2 = some (state.frame) := by
    simp (disch := decide) only [m58,m57,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in22]
  have h58 := op58 b l58 r58_2
  let m59 := writeAdvanced base 58 m58 .x11 ((state.frame + 64#64))
  have l59 : Live p s base m59 59 := l58.written .x11 _ rfl rfl
  change Prefix p base stop state m58 [event base 58] m59 at h58
  have r59_2 : m59.regs.get? .x2 = some (state.frame) := by
    simp (disch := decide) only [m59,m58,m57,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in22]
  have h59 := field_prefix b l59.stable l59.image 59 l59.pc
    (ptr := state.frame) (address := (state.frame+192#64)) (.Regidx 12) (.Regidx 2) 192 rfl rfl
    (loan := (.wordAt (scratch b 192 (by decide) (by decide)))) (scratch b 192 (by decide) (by decide)).aligned
    (fun u regs => reg2 u _ (prep_read r59_2 regs (by decide))) .x12 rfl (by decide) put12
  have v59 : mappedBytes (p.view m59) (state.frame+192#64) 8 = ShellSockaddr.resultLength state.request.address := val59
  rw [v59, observe59 _ _ _ r59_2] at h59
  let m60 := writeAdvanced base 59 m59 .x12 (ShellSockaddr.resultLength state.request.address)
  have l60 : Live p s base m60 60 := l59.written .x12 _ rfl rfl
  change Prefix p base stop state m59 [event base 59 (some ((state.frame+192#64),8))] m60 at h59
  have h60 := op60 b l60
  let m61 := writeAdvanced base 60 m60 .x17 (200#64)
  have l61 : Live p s base m61 61 := l60.written .x17 _ rfl rfl
  change Prefix p base stop state m60 [event base 60] m61 at h60
  have r61_2 : m61.regs.get? .x2 = some (state.frame) := by
    simp (disch := decide) only [m61,m60,m59,m58,m57,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in22]
  have r61_9 : m61.regs.get? .x9 = some (state.ctx) := by
    simp (disch := decide) only [m61,m60,m59,m58,m57,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in22]
  have r61_18 : m61.regs.get? .x18 = some (state.input) := by
    simp (disch := decide) only [m61,m60,m59,m58,m57,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in22]
  have r61_19 : m61.regs.get? .x19 = some (state.result) := by
    simp (disch := decide) only [m61,m60,m59,m58,m57,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in22]
  have r61_22 : m61.regs.get? .x22 = some (fd) := by
    simp (disch := decide) only [m61,m60,m59,m58,m57,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in22]
  have r61_10 : m61.regs.get? .x10 = some (fd) := by
    simp (disch := decide) only [m61,m60,m59,m58,m57,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in22]
  have r61_11 : m61.regs.get? .x11 = some ((state.frame + 64#64)) := by
    simp (disch := decide) only [m61,m60,m59,m58,m57,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in22]
  have r61_12 : m61.regs.get? .x12 = some (ShellSockaddr.resultLength state.request.address) := by
    simp (disch := decide) only [m61,m60,m59,m58,m57,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in22]
  have r61_17 : m61.regs.get? .x17 = some (200#64) := by
    simp (disch := decide) only [m61,m60,m59,m58,m57,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in22]
  exact ⟨m61,h57.append (h58.append (h59.append (h60))),l61,r61_2,r61_9,r61_18,r61_19,r61_22,r61_10,r61_11,r61_12,r61_17,rfl⟩

end Libp2p.ShellListen.RISCV64
