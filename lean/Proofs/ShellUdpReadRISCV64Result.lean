import Proofs.ShellUdpReadRISCV64Memory
namespace Libp2p.ShellUdpRead.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers patchWord)
set_option maxRecDepth 19000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

variable {p : Placement} {s t v u : Machine} {base stop : Address} {state : Args}



theorem doResult (b : Boundary p s base state stop) (live : Live p s base t 36)
    {q : Request} {rc : Word}
    (in2 : t.regs.get? .x2 = some (state.frame))
    (in9 : t.regs.get? .x9 = some (state.ctx))
    (in18 : t.regs.get? .x18 = some (state.events))
    (in19 : t.regs.get? .x19 = some (word state.request.index))
    (in20 : t.regs.get? .x20 = some (state.request.socket))
    (in21 : t.regs.get? .x21 = some ((state.events+word q.cursor)))
    (in10 : t.regs.get? .x10 = some (rc))
    : ∃ u, Prefix p base stop state t ([event base 36,event base 37]) u ∧
      Live p s base u 38 ∧
      u.regs.get? .x2 = some (state.frame) ∧
      u.regs.get? .x9 = some (state.ctx) ∧
      u.regs.get? .x18 = some (state.events) ∧
      u.regs.get? .x19 = some (word state.request.index) ∧
      u.regs.get? .x20 = some (state.request.socket) ∧
      u.regs.get? .x21 = some ((state.events+word q.cursor)) ∧
      u.regs.get? .x10 = some (rc) ∧
      u.regs.get? .x5 = some ((1#64 <<< (11 : Nat))) ∧
      u.mem = t.mem := by
  let m36 := t
  have l36 : Live p s base m36 36 := live
  have h36 := op36 b l36
  let m37 := writeAdvanced base 36 m36 .x5 (1#64)
  have l37 : Live p s base m37 37 := l36.written .x5 _ rfl rfl
  change Prefix p base stop state m36 [event base 36] m37 at h36
  have r37_5 : m37.regs.get? .x5 = some (1#64) := by
    simp (disch := decide) only [m37,m36,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in20,in21,in10]
  have h37 := op37 b l37 r37_5
  let m38 := writeAdvanced base 37 m37 .x5 ((1#64 <<< (11 : Nat)))
  have l38 : Live p s base m38 38 := l37.written .x5 _ rfl rfl
  change Prefix p base stop state m37 [event base 37] m38 at h37
  have r38_2 : m38.regs.get? .x2 = some (state.frame) := by
    simp (disch := decide) only [m38,m37,m36,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in20,in21,in10]
  have r38_9 : m38.regs.get? .x9 = some (state.ctx) := by
    simp (disch := decide) only [m38,m37,m36,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in20,in21,in10]
  have r38_18 : m38.regs.get? .x18 = some (state.events) := by
    simp (disch := decide) only [m38,m37,m36,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in20,in21,in10]
  have r38_19 : m38.regs.get? .x19 = some (word state.request.index) := by
    simp (disch := decide) only [m38,m37,m36,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in20,in21,in10]
  have r38_20 : m38.regs.get? .x20 = some (state.request.socket) := by
    simp (disch := decide) only [m38,m37,m36,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in20,in21,in10]
  have r38_21 : m38.regs.get? .x21 = some ((state.events+word q.cursor)) := by
    simp (disch := decide) only [m38,m37,m36,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in20,in21,in10]
  have r38_10 : m38.regs.get? .x10 = some (rc) := by
    simp (disch := decide) only [m38,m37,m36,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in20,in21,in10]
  have r38_5 : m38.regs.get? .x5 = some ((1#64 <<< (11 : Nat))) := by
    simp (disch := decide) only [m38,m37,m36,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in20,in21,in10]
  exact ⟨m38,h36.append (h37),l38,r38_2,r38_9,r38_18,r38_19,r38_20,r38_21,r38_10,r38_5,rfl⟩

end Libp2p.ShellUdpRead.RISCV64
