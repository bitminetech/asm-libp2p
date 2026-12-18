import Proofs.ShellAcceptPendingRISCV64Memory
namespace Libp2p.ShellAcceptPending.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers patchWord)
set_option maxRecDepth 19000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

variable {p : Placement} {s t v u : Machine} {base stop : Address} {state : Args}



theorem doAdvance (b : Boundary p s base state stop) (live : Live p s base t 25)
    {q : Request} {j n : Nat}
    (in2 : t.regs.get? .x2 = some (state.frame))
    (in9 : t.regs.get? .x9 = some (state.ctx))
    (in18 : t.regs.get? .x18 = some (state.events))
    (in19 : t.regs.get? .x19 = some (state.request.listener))
    (in20 : t.regs.get? .x20 = some ((state.slot j)))
    (in21 : t.regs.get? .x21 = some ((state.events+word q.cursor)))
    (in22 : t.regs.get? .x22 = some (word n))
    : ∃ u, Prefix p base stop state t ([event base 25,event base 26]) u ∧
      Live p s base u 27 ∧
      u.regs.get? .x2 = some (state.frame) ∧
      u.regs.get? .x9 = some (state.ctx) ∧
      u.regs.get? .x18 = some (state.events) ∧
      u.regs.get? .x19 = some (state.request.listener) ∧
      u.regs.get? .x20 = some (((state.slot j) + 8#64)) ∧
      u.regs.get? .x21 = some ((state.events+word q.cursor)) ∧
      u.regs.get? .x22 = some ((word n + 18446744073709551615#64)) ∧
      u.mem = t.mem := by
  let m25 := t
  have l25 : Live p s base m25 25 := live
  have r25_20 : m25.regs.get? .x20 = some ((state.slot j)) := by
    simp (disch := decide) only [m25,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in20,in21,in22]
  have h25 := op25 b l25 r25_20
  let m26 := writeAdvanced base 25 m25 .x20 (((state.slot j) + 8#64))
  have l26 : Live p s base m26 26 := l25.written .x20 _ rfl rfl
  change Prefix p base stop state m25 [event base 25] m26 at h25
  have r26_22 : m26.regs.get? .x22 = some (word n) := by
    simp (disch := decide) only [m26,m25,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in20,in21,in22]
  have h26 := op26 b l26 r26_22
  let m27 := writeAdvanced base 26 m26 .x22 ((word n + 18446744073709551615#64))
  have l27 : Live p s base m27 27 := l26.written .x22 _ rfl rfl
  change Prefix p base stop state m26 [event base 26] m27 at h26
  have r27_2 : m27.regs.get? .x2 = some (state.frame) := by
    simp (disch := decide) only [m27,m26,m25,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in20,in21,in22]
  have r27_9 : m27.regs.get? .x9 = some (state.ctx) := by
    simp (disch := decide) only [m27,m26,m25,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in20,in21,in22]
  have r27_18 : m27.regs.get? .x18 = some (state.events) := by
    simp (disch := decide) only [m27,m26,m25,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in20,in21,in22]
  have r27_19 : m27.regs.get? .x19 = some (state.request.listener) := by
    simp (disch := decide) only [m27,m26,m25,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in20,in21,in22]
  have r27_20 : m27.regs.get? .x20 = some (((state.slot j) + 8#64)) := by
    simp (disch := decide) only [m27,m26,m25,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in20,in21,in22]
  have r27_21 : m27.regs.get? .x21 = some ((state.events+word q.cursor)) := by
    simp (disch := decide) only [m27,m26,m25,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in20,in21,in22]
  have r27_22 : m27.regs.get? .x22 = some ((word n + 18446744073709551615#64)) := by
    simp (disch := decide) only [m27,m26,m25,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in20,in21,in22]
  exact ⟨m27,h25.append (h26),l27,r27_2,r27_9,r27_18,r27_19,r27_20,r27_21,r27_22,rfl⟩

end Libp2p.ShellAcceptPending.RISCV64
