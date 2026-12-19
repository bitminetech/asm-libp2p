import Proofs.ConnTeardownRISCV64Shield
import Models.ConnTeardownRISCV64Sites
import Proofs.ConnTeardownRISCV64Jump
noncomputable section

namespace Libp2p.ConnTeardown.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

variable {p : Mapping} {c : Call} {s t u : Machine} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false

theorem toDepart (e : Boundary c p s) (h : At c p s t (c.base+648))
    (in0 : t.regs.get? .x10 = some (c.a.state))
    (in1 : t.regs.get? .x11 = some (c.frame+64))
    (in2 : t.regs.get? .x12 = some (c.a.actions)) :
    ∃ u, Segment c.base c.caller t (departCallEvents c) u ∧ Held c p s u ∧ DepartSite c u ∧
    Untouched c.a (view p t) (view p u) ∧ Beyond c (view p t) (view p u) := by
  have l : Live c p s t 162 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  obtain ⟨call,stable⟩ := transferDepart e l
  let u := enterDepart c.base t
  have run : Recorded c (event c.base 162) t u := call.recorded rfl
  have site : DepartSite c u := by
    refine ⟨read_put _ _ _,?_,?_,?_,?_,?_⟩
    · simp (disch := decide) only [u,enterDepart_other,h.stack]
    · unfold u enterDepart
      rw [read_put_other _ _ _ _ (by decide),read_put,linkDepart]
      rfl
    all_goals simp (disch := decide) only [u,enterDepart_other,in0,in1,in2]
  exact ⟨u,run (.done _),⟨stable,h.frame,h.saved⟩,site,fun _ _ => rfl,fun _ _ => rfl⟩

theorem toReserve (e : Boundary c p s) (h : At c p s t (c.base+716))
    (in0 : t.regs.get? .x10 = some (c.a.actions))
    (in1 : t.regs.get? .x11 = some (c.frame+64)) :
    ∃ u, Segment c.base c.caller t (reserveCallEvents c) u ∧ Held c p s u ∧ ReserveSite c u ∧
    Untouched c.a (view p t) (view p u) ∧ Beyond c (view p t) (view p u) := by
  have l : Live c p s t 179 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  obtain ⟨call,stable⟩ := transferReserve e l
  let u := enterReserve c.base t
  have run : Recorded c (event c.base 179) t u := call.recorded rfl
  have site : ReserveSite c u := by
    refine ⟨read_put _ _ _,?_,?_,?_,?_⟩
    · simp (disch := decide) only [u,enterReserve_other,h.stack]
    · unfold u enterReserve
      rw [read_put_other _ _ _ _ (by decide),read_put,linkReserve]
      rfl
    all_goals simp (disch := decide) only [u,enterReserve_other,in0,in1]
  exact ⟨u,run (.done _),⟨stable,h.frame,h.saved⟩,site,fun _ _ => rfl,fun _ _ => rfl⟩

theorem toRelease (e : Boundary c p s) (h : At c p s t (c.base+800))
    (in0 : t.regs.get? .x10 = some (c.a.state))
    (in1 : t.regs.get? .x11 = some (c.frame+64)) :
    ∃ u, Segment c.base c.caller t (releaseCallEvents c) u ∧ Held c p s u ∧ ReleaseSite c u ∧
    Untouched c.a (view p t) (view p u) ∧ Beyond c (view p t) (view p u) := by
  have l : Live c p s t 200 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  obtain ⟨call,stable⟩ := transferRelease e l
  let u := enterRelease c.base t
  have run : Recorded c (event c.base 200) t u := call.recorded rfl
  have site : ReleaseSite c u := by
    refine ⟨read_put _ _ _,?_,?_,?_,?_⟩
    · simp (disch := decide) only [u,enterRelease_other,h.stack]
    · unfold u enterRelease
      rw [read_put_other _ _ _ _ (by decide),read_put,linkRelease]
      rfl
    all_goals simp (disch := decide) only [u,enterRelease_other,in0,in1]
  exact ⟨u,run (.done _),⟨stable,h.frame,h.saved⟩,site,fun _ _ => rfl,fun _ _ => rfl⟩


end Libp2p.ConnTeardown.RISCV64
