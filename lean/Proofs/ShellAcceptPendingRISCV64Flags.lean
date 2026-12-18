import Proofs.ShellAcceptPendingRISCV64Memory
namespace Libp2p.ShellAcceptPending.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers patchWord)
set_option maxRecDepth 19000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

variable {p : Placement} {s t v u : Machine} {base stop : Address} {state : Args}



theorem doFlags (b : Boundary p s base state stop) (live : Live p s base t 34)
    {q : Request} {j : Nat}
    (in2 : t.regs.get? .x2 = some (state.frame))
    (in9 : t.regs.get? .x9 = some (state.ctx))
    (in18 : t.regs.get? .x18 = some (state.events))
    (in19 : t.regs.get? .x19 = some (state.request.listener))
    (in20 : t.regs.get? .x20 = some ((state.slot j)))
    (in21 : t.regs.get? .x21 = some ((state.events+word q.cursor)))
    (in10 : t.regs.get? .x10 = some (state.request.listener))
    (in11 : t.regs.get? .x11 = some ((state.frame+64#64)))
    (in12 : t.regs.get? .x12 = some ((state.frame+192#64)))
    : ∃ u, Prefix p base stop state t ([event base 34,event base 35,event base 36]) u ∧
      Live p s base u 37 ∧
      u.regs.get? .x2 = some (state.frame) ∧
      u.regs.get? .x9 = some (state.ctx) ∧
      u.regs.get? .x18 = some (state.events) ∧
      u.regs.get? .x19 = some (state.request.listener) ∧
      u.regs.get? .x20 = some ((state.slot j)) ∧
      u.regs.get? .x21 = some ((state.events+word q.cursor)) ∧
      u.regs.get? .x10 = some (state.request.listener) ∧
      u.regs.get? .x11 = some ((state.frame+64#64)) ∧
      u.regs.get? .x12 = some ((state.frame+192#64)) ∧
      u.regs.get? .x13 = some ((528384#64 + 18446744073709549568#64)) ∧
      u.regs.get? .x17 = some (242#64) ∧
      u.mem = t.mem := by
  let m34 := t
  have l34 : Live p s base m34 34 := live
  have h34 := op34 b l34
  let m35 := writeAdvanced base 34 m34 .x13 (528384#64)
  have l35 : Live p s base m35 35 := l34.written .x13 _ rfl rfl
  change Prefix p base stop state m34 [event base 34] m35 at h34
  have r35_13 : m35.regs.get? .x13 = some (528384#64) := by
    simp (disch := decide) only [m35,m34,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in20,in21,in10,in11,in12]
  have h35 := op35 b l35 r35_13
  let m36 := writeAdvanced base 35 m35 .x13 ((528384#64 + 18446744073709549568#64))
  have l36 : Live p s base m36 36 := l35.written .x13 _ rfl rfl
  change Prefix p base stop state m35 [event base 35] m36 at h35
  have h36 := op36 b l36
  let m37 := writeAdvanced base 36 m36 .x17 (242#64)
  have l37 : Live p s base m37 37 := l36.written .x17 _ rfl rfl
  change Prefix p base stop state m36 [event base 36] m37 at h36
  have r37_2 : m37.regs.get? .x2 = some (state.frame) := by
    simp (disch := decide) only [m37,m36,m35,m34,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in20,in21,in10,in11,in12]
  have r37_9 : m37.regs.get? .x9 = some (state.ctx) := by
    simp (disch := decide) only [m37,m36,m35,m34,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in20,in21,in10,in11,in12]
  have r37_18 : m37.regs.get? .x18 = some (state.events) := by
    simp (disch := decide) only [m37,m36,m35,m34,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in20,in21,in10,in11,in12]
  have r37_19 : m37.regs.get? .x19 = some (state.request.listener) := by
    simp (disch := decide) only [m37,m36,m35,m34,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in20,in21,in10,in11,in12]
  have r37_20 : m37.regs.get? .x20 = some ((state.slot j)) := by
    simp (disch := decide) only [m37,m36,m35,m34,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in20,in21,in10,in11,in12]
  have r37_21 : m37.regs.get? .x21 = some ((state.events+word q.cursor)) := by
    simp (disch := decide) only [m37,m36,m35,m34,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in20,in21,in10,in11,in12]
  have r37_10 : m37.regs.get? .x10 = some (state.request.listener) := by
    simp (disch := decide) only [m37,m36,m35,m34,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in20,in21,in10,in11,in12]
  have r37_11 : m37.regs.get? .x11 = some ((state.frame+64#64)) := by
    simp (disch := decide) only [m37,m36,m35,m34,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in20,in21,in10,in11,in12]
  have r37_12 : m37.regs.get? .x12 = some ((state.frame+192#64)) := by
    simp (disch := decide) only [m37,m36,m35,m34,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in20,in21,in10,in11,in12]
  have r37_13 : m37.regs.get? .x13 = some ((528384#64 + 18446744073709549568#64)) := by
    simp (disch := decide) only [m37,m36,m35,m34,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in20,in21,in10,in11,in12]
  have r37_17 : m37.regs.get? .x17 = some (242#64) := by
    simp (disch := decide) only [m37,m36,m35,m34,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in20,in21,in10,in11,in12]
  exact ⟨m37,h34.append (h35.append (h36)),l37,r37_2,r37_9,r37_18,r37_19,r37_20,r37_21,r37_10,r37_11,r37_12,r37_13,r37_17,rfl⟩

end Libp2p.ShellAcceptPending.RISCV64
