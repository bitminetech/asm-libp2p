import Proofs.ShellAcceptPendingRISCV64Memory
namespace Libp2p.ShellAcceptPending.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers patchWord)
set_option maxRecDepth 19000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

variable {p : Placement} {s t v u : Machine} {base stop : Address} {state : Args}



theorem doAddress (b : Boundary p s base state stop) (live : Live p s base t 51)
    {q : Request} {j : Nat} {fd : Address}
    (in2 : t.regs.get? .x2 = some (state.frame))
    (in9 : t.regs.get? .x9 = some (state.ctx))
    (in18 : t.regs.get? .x18 = some (state.events))
    (in19 : t.regs.get? .x19 = some (state.request.listener))
    (in20 : t.regs.get? .x20 = some ((state.slot j)))
    (in21 : t.regs.get? .x21 = some ((state.events+word q.cursor)))
    (in22 : t.regs.get? .x22 = some (fd))
    : ∃ u, Prefix p base stop state t ([event base 51,event base 52,event base 53]) u ∧
      Live p s base u 54 ∧
      u.regs.get? .x2 = some (state.frame) ∧
      u.regs.get? .x9 = some (state.ctx) ∧
      u.regs.get? .x18 = some (state.events) ∧
      u.regs.get? .x19 = some (state.request.listener) ∧
      u.regs.get? .x20 = some ((state.slot j)) ∧
      u.regs.get? .x21 = some ((state.events+word q.cursor)) ∧
      u.regs.get? .x22 = some (fd) ∧
      u.regs.get? .x10 = some ((state.frame + 64#64)) ∧
      u.regs.get? .x11 = some ((state.frame + 192#64)) ∧
      u.regs.get? .x12 = some (((state.events+word q.cursor) + 24#64)) ∧
      u.mem = t.mem := by
  let m51 := t
  have l51 : Live p s base m51 51 := live
  have r51_2 : m51.regs.get? .x2 = some (state.frame) := by
    simp (disch := decide) only [m51,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in20,in21,in22]
  have h51 := op51 b l51 r51_2
  let m52 := writeAdvanced base 51 m51 .x10 ((state.frame + 64#64))
  have l52 : Live p s base m52 52 := l51.written .x10 _ rfl rfl
  change Prefix p base stop state m51 [event base 51] m52 at h51
  have r52_2 : m52.regs.get? .x2 = some (state.frame) := by
    simp (disch := decide) only [m52,m51,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in20,in21,in22]
  have h52 := op52 b l52 r52_2
  let m53 := writeAdvanced base 52 m52 .x11 ((state.frame + 192#64))
  have l53 : Live p s base m53 53 := l52.written .x11 _ rfl rfl
  change Prefix p base stop state m52 [event base 52] m53 at h52
  have r53_21 : m53.regs.get? .x21 = some ((state.events+word q.cursor)) := by
    simp (disch := decide) only [m53,m52,m51,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in20,in21,in22]
  have h53 := op53 b l53 r53_21
  let m54 := writeAdvanced base 53 m53 .x12 (((state.events+word q.cursor) + 24#64))
  have l54 : Live p s base m54 54 := l53.written .x12 _ rfl rfl
  change Prefix p base stop state m53 [event base 53] m54 at h53
  have r54_2 : m54.regs.get? .x2 = some (state.frame) := by
    simp (disch := decide) only [m54,m53,m52,m51,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in20,in21,in22]
  have r54_9 : m54.regs.get? .x9 = some (state.ctx) := by
    simp (disch := decide) only [m54,m53,m52,m51,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in20,in21,in22]
  have r54_18 : m54.regs.get? .x18 = some (state.events) := by
    simp (disch := decide) only [m54,m53,m52,m51,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in20,in21,in22]
  have r54_19 : m54.regs.get? .x19 = some (state.request.listener) := by
    simp (disch := decide) only [m54,m53,m52,m51,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in20,in21,in22]
  have r54_20 : m54.regs.get? .x20 = some ((state.slot j)) := by
    simp (disch := decide) only [m54,m53,m52,m51,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in20,in21,in22]
  have r54_21 : m54.regs.get? .x21 = some ((state.events+word q.cursor)) := by
    simp (disch := decide) only [m54,m53,m52,m51,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in20,in21,in22]
  have r54_22 : m54.regs.get? .x22 = some (fd) := by
    simp (disch := decide) only [m54,m53,m52,m51,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in20,in21,in22]
  have r54_10 : m54.regs.get? .x10 = some ((state.frame + 64#64)) := by
    simp (disch := decide) only [m54,m53,m52,m51,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in20,in21,in22]
  have r54_11 : m54.regs.get? .x11 = some ((state.frame + 192#64)) := by
    simp (disch := decide) only [m54,m53,m52,m51,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in20,in21,in22]
  have r54_12 : m54.regs.get? .x12 = some (((state.events+word q.cursor) + 24#64)) := by
    simp (disch := decide) only [m54,m53,m52,m51,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in20,in21,in22]
  exact ⟨m54,h51.append (h52.append (h53)),l54,r54_2,r54_9,r54_18,r54_19,r54_20,r54_21,r54_22,r54_10,r54_11,r54_12,rfl⟩

end Libp2p.ShellAcceptPending.RISCV64
