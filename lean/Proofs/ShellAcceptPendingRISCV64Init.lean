import Proofs.ShellAcceptPendingRISCV64Memory
namespace Libp2p.ShellAcceptPending.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers patchWord)
set_option maxRecDepth 19000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

variable {p : Placement} {s t v u : Machine} {base stop : Address} {state : Args}



theorem doInit (b : Boundary p s base state stop) (live : Live p s base t 18)
    {q : Request}
    (in2 : t.regs.get? .x2 = some (state.frame))
    (in9 : t.regs.get? .x9 = some (state.ctx))
    (in18 : t.regs.get? .x18 = some (state.events))
    (in19 : t.regs.get? .x19 = some (state.request.listener))
    (in6 : t.regs.get? .x6 = some (word q.offset))
    (in7 : t.regs.get? .x7 = some (word q.count))
    : ∃ u, Prefix p base stop state t ([event base 18,event base 19,event base 20,event base 21]) u ∧
      Live p s base u 22 ∧
      u.regs.get? .x2 = some (state.frame) ∧
      u.regs.get? .x9 = some (state.ctx) ∧
      u.regs.get? .x18 = some (state.events) ∧
      u.regs.get? .x19 = some (state.request.listener) ∧
      u.regs.get? .x20 = some ((state.ctx + 136#64)) ∧
      u.regs.get? .x21 = some (((state.events + word q.offset) + word q.count)) ∧
      u.regs.get? .x22 = some (16#64) ∧
      u.mem = t.mem := by
  let m18 := t
  have l18 : Live p s base m18 18 := live
  have r18_18 : m18.regs.get? .x18 = some (state.events) := by
    simp (disch := decide) only [m18,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in6,in7]
  have r18_6 : m18.regs.get? .x6 = some (word q.offset) := by
    simp (disch := decide) only [m18,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in6,in7]
  have h18 := op18 b l18 r18_18 r18_6
  let m19 := writeAdvanced base 18 m18 .x21 ((state.events + word q.offset))
  have l19 : Live p s base m19 19 := l18.written .x21 _ rfl rfl
  change Prefix p base stop state m18 [event base 18] m19 at h18
  have r19_21 : m19.regs.get? .x21 = some ((state.events + word q.offset)) := by
    simp (disch := decide) only [m19,m18,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in6,in7]
  have r19_7 : m19.regs.get? .x7 = some (word q.count) := by
    simp (disch := decide) only [m19,m18,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in6,in7]
  have h19 := op19 b l19 r19_21 r19_7
  let m20 := writeAdvanced base 19 m19 .x21 (((state.events + word q.offset) + word q.count))
  have l20 : Live p s base m20 20 := l19.written .x21 _ rfl rfl
  change Prefix p base stop state m19 [event base 19] m20 at h19
  have r20_9 : m20.regs.get? .x9 = some (state.ctx) := by
    simp (disch := decide) only [m20,m19,m18,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in6,in7]
  have h20 := op20 b l20 r20_9
  let m21 := writeAdvanced base 20 m20 .x20 ((state.ctx + 136#64))
  have l21 : Live p s base m21 21 := l20.written .x20 _ rfl rfl
  change Prefix p base stop state m20 [event base 20] m21 at h20
  have h21 := op21 b l21
  let m22 := writeAdvanced base 21 m21 .x22 (16#64)
  have l22 : Live p s base m22 22 := l21.written .x22 _ rfl rfl
  change Prefix p base stop state m21 [event base 21] m22 at h21
  have r22_2 : m22.regs.get? .x2 = some (state.frame) := by
    simp (disch := decide) only [m22,m21,m20,m19,m18,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in6,in7]
  have r22_9 : m22.regs.get? .x9 = some (state.ctx) := by
    simp (disch := decide) only [m22,m21,m20,m19,m18,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in6,in7]
  have r22_18 : m22.regs.get? .x18 = some (state.events) := by
    simp (disch := decide) only [m22,m21,m20,m19,m18,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in6,in7]
  have r22_19 : m22.regs.get? .x19 = some (state.request.listener) := by
    simp (disch := decide) only [m22,m21,m20,m19,m18,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in6,in7]
  have r22_20 : m22.regs.get? .x20 = some ((state.ctx + 136#64)) := by
    simp (disch := decide) only [m22,m21,m20,m19,m18,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in6,in7]
  have r22_21 : m22.regs.get? .x21 = some (((state.events + word q.offset) + word q.count)) := by
    simp (disch := decide) only [m22,m21,m20,m19,m18,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in6,in7]
  have r22_22 : m22.regs.get? .x22 = some (16#64) := by
    simp (disch := decide) only [m22,m21,m20,m19,m18,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in6,in7]
  exact ⟨m22,h18.append (h19.append (h20.append (h21))),l22,r22_2,r22_9,r22_18,r22_19,r22_20,r22_21,r22_22,rfl⟩

end Libp2p.ShellAcceptPending.RISCV64
