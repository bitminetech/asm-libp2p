import Proofs.ShellUdpReadRISCV64Memory
namespace Libp2p.ShellUdpRead.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers patchWord)
set_option maxRecDepth 19000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

variable {p : Placement} {s t v u : Machine} {base stop : Address} {state : Args}



theorem doAddress (b : Boundary p s base state stop) (live : Live p s base t 39)
    {q : Request} {n : Nat}
    (in2 : t.regs.get? .x2 = some (state.frame))
    (in9 : t.regs.get? .x9 = some (state.ctx))
    (in18 : t.regs.get? .x18 = some (state.events))
    (in19 : t.regs.get? .x19 = some (word state.request.index))
    (in20 : t.regs.get? .x20 = some (state.request.socket))
    (in21 : t.regs.get? .x21 = some ((state.events+word q.cursor)))
    (in10 : t.regs.get? .x10 = some (word n))
    : ∃ u, Prefix p base stop state t ([event base 39,event base 40,event base 41,event base 42]) u ∧
      Live p s base u 43 ∧
      u.regs.get? .x2 = some (state.frame) ∧
      u.regs.get? .x9 = some (state.ctx) ∧
      u.regs.get? .x18 = some (state.events) ∧
      u.regs.get? .x19 = some (word state.request.index) ∧
      u.regs.get? .x20 = some (state.request.socket) ∧
      u.regs.get? .x21 = some ((state.events+word q.cursor)) ∧
      u.regs.get? .x22 = some (word n) ∧
      u.regs.get? .x10 = some ((state.frame + 64#64)) ∧
      u.regs.get? .x11 = some ((state.frame + 192#64)) ∧
      u.regs.get? .x12 = some (((state.events+word q.cursor) + 24#64)) ∧
      u.mem = t.mem := by
  let m39 := t
  have l39 : Live p s base m39 39 := live
  have r39_10 : m39.regs.get? .x10 = some (word n) := by
    simp (disch := decide) only [m39,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in20,in21,in10]
  have h39 := op39 b l39 r39_10
  rw [BitVec.add_zero] at h39
  let m40 := writeAdvanced base 39 m39 .x22 (word n)
  have l40 : Live p s base m40 40 := l39.written .x22 _ rfl rfl
  change Prefix p base stop state m39 [event base 39] m40 at h39
  have r40_2 : m40.regs.get? .x2 = some (state.frame) := by
    simp (disch := decide) only [m40,m39,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in20,in21,in10]
  have h40 := op40 b l40 r40_2
  let m41 := writeAdvanced base 40 m40 .x10 ((state.frame + 64#64))
  have l41 : Live p s base m41 41 := l40.written .x10 _ rfl rfl
  change Prefix p base stop state m40 [event base 40] m41 at h40
  have r41_2 : m41.regs.get? .x2 = some (state.frame) := by
    simp (disch := decide) only [m41,m40,m39,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in20,in21,in10]
  have h41 := op41 b l41 r41_2
  let m42 := writeAdvanced base 41 m41 .x11 ((state.frame + 192#64))
  have l42 : Live p s base m42 42 := l41.written .x11 _ rfl rfl
  change Prefix p base stop state m41 [event base 41] m42 at h41
  have r42_21 : m42.regs.get? .x21 = some ((state.events+word q.cursor)) := by
    simp (disch := decide) only [m42,m41,m40,m39,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in20,in21,in10]
  have h42 := op42 b l42 r42_21
  let m43 := writeAdvanced base 42 m42 .x12 (((state.events+word q.cursor) + 24#64))
  have l43 : Live p s base m43 43 := l42.written .x12 _ rfl rfl
  change Prefix p base stop state m42 [event base 42] m43 at h42
  have r43_2 : m43.regs.get? .x2 = some (state.frame) := by
    simp (disch := decide) only [m43,m42,m41,m40,m39,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in20,in21,in10]
  have r43_9 : m43.regs.get? .x9 = some (state.ctx) := by
    simp (disch := decide) only [m43,m42,m41,m40,m39,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in20,in21,in10]
  have r43_18 : m43.regs.get? .x18 = some (state.events) := by
    simp (disch := decide) only [m43,m42,m41,m40,m39,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in20,in21,in10]
  have r43_19 : m43.regs.get? .x19 = some (word state.request.index) := by
    simp (disch := decide) only [m43,m42,m41,m40,m39,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in20,in21,in10]
  have r43_20 : m43.regs.get? .x20 = some (state.request.socket) := by
    simp (disch := decide) only [m43,m42,m41,m40,m39,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in20,in21,in10]
  have r43_21 : m43.regs.get? .x21 = some ((state.events+word q.cursor)) := by
    simp (disch := decide) only [m43,m42,m41,m40,m39,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in20,in21,in10]
  have r43_22 : m43.regs.get? .x22 = some (word n) := by
    simp (disch := decide) only [m43,m42,m41,m40,m39,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in20,in21,in10]
  have r43_10 : m43.regs.get? .x10 = some ((state.frame + 64#64)) := by
    simp (disch := decide) only [m43,m42,m41,m40,m39,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in20,in21,in10]
  have r43_11 : m43.regs.get? .x11 = some ((state.frame + 192#64)) := by
    simp (disch := decide) only [m43,m42,m41,m40,m39,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in20,in21,in10]
  have r43_12 : m43.regs.get? .x12 = some (((state.events+word q.cursor) + 24#64)) := by
    simp (disch := decide) only [m43,m42,m41,m40,m39,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in20,in21,in10]
  exact ⟨m43,h39.append (h40.append (h41.append (h42))),l43,r43_2,r43_9,r43_18,r43_19,r43_20,r43_21,r43_22,r43_10,r43_11,r43_12,rfl⟩

end Libp2p.ShellUdpRead.RISCV64
