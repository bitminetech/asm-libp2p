import Proofs.ShellClockRISCV64Control
namespace Libp2p.ShellClock.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers patchWord)
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

variable {p : Placement} {s t v : Machine} {base state stop : Address} {q : Samples}

open Libp2p.ShellAddress.RISCV64 (aligned_at)

theorem go0 (b : Boundary p s base state stop) :
    ∃ u, Prefix p base stop state s
      [event base 0,event base 1,event base 2,event base 3] u ∧
      Live p s base u 4 ∧ arguments state u 4 ∧ u.regs.get? .x16 = some state ∧
      u.mem = s.mem := by
  let m0 := s
  have l0 : Live p s base m0 0 := ⟨Stable.refl _ _,b.image,by simpa [sitePC,siteAt,sites] using b.pc⟩
  have r0_10 : m0.regs.get? .x10 = some (state) := by
    simp (disch := decide) only [m0,stored,patch_regs,writeAdvanced,finishAt,prepared,
      read_put,read_put_other,b.statePointer]
  have h0 := op0 b l0 r0_10
  rw [BitVec.add_zero] at h0
  let m1 := writeAdvanced base 0 m0 .x16 (state)
  have l1 : Live p s base m1 1 := l0.written .x16 _ rfl rfl
  change Prefix p base stop state m0 [event base 0] m1 at h0
  have h1 := constant_prefix b l1.stable l1.image 1 l1.pc (.Regidx 10) .x10 (by decide) rfl 1 rfl put10
  rw [observe_quiet _ _ _ (by decide)] at h1
  let m2 := writeAdvanced base 1 m1 .x10 (1#64)
  have l2 : Live p s base m2 2 := l1.written .x10 _ rfl rfl
  change Prefix p base stop state m1 [event base 1] m2 at h1
  have r2_16 : m2.regs.get? .x16 = some (state) := by
    simp (disch := decide) only [m2,m1,m0,stored,patch_regs,writeAdvanced,finishAt,prepared,
      read_put,read_put_other,b.statePointer]
  have h2 := op2 b l2 r2_16
  let m3 := writeAdvanced base 2 m2 .x11 (state+8#64)
  have l3 : Live p s base m3 3 := l2.written .x11 _ rfl rfl
  change Prefix p base stop state m2 [event base 2] m3 at h2
  have h3 := constant_prefix b l3.stable l3.image 3 l3.pc (.Regidx 17) .x17 (by decide) rfl 113 rfl put17
  rw [observe_quiet _ _ _ (by decide)] at h3
  let m4 := writeAdvanced base 3 m3 .x17 (113#64)
  have l4 : Live p s base m4 4 := l3.written .x17 _ rfl rfl
  change Prefix p base stop state m3 [event base 3] m4 at h3
  have r4_10 : m4.regs.get? .x10 = some (1#64) := by
    simp (disch := decide) only [m4,m3,m2,m1,m0,stored,patch_regs,writeAdvanced,finishAt,prepared,
      read_put,read_put_other,b.statePointer]
  have r4_11 : m4.regs.get? .x11 = some (state+8#64) := by
    simp (disch := decide) only [m4,m3,m2,m1,m0,stored,patch_regs,writeAdvanced,finishAt,prepared,
      read_put,read_put_other,b.statePointer]
  have r4_17 : m4.regs.get? .x17 = some (113#64) := by
    simp (disch := decide) only [m4,m3,m2,m1,m0,stored,patch_regs,writeAdvanced,finishAt,prepared,
      read_put,read_put_other,b.statePointer]
  have r4_16 : m4.regs.get? .x16 = some (state) := by
    simp (disch := decide) only [m4,m3,m2,m1,m0,stored,patch_regs,writeAdvanced,finishAt,prepared,
      read_put,read_put_other,b.statePointer]
  refine ⟨m4,h0.append (h1.append (h2.append (h3))),l4,?_,r4_16,rfl⟩
  exact ⟨r4_10,r4_11,r4_17⟩

end Libp2p.ShellClock.RISCV64
