import Proofs.QDialFailedRISCV64Shield
import Models.QDialFailedRISCV64Sites
import Proofs.QDialFailedRISCV64Jump
noncomputable section

namespace Libp2p.QDialFailed.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

variable {p : Mapping} {c : Call} {s t u : Machine} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false

theorem toSearch (e : Boundary c p s) (h : At c p s t (c.base+28))
    (in0 : t.regs.get? .x10 = some (c.a.state))
    (in1 : t.regs.get? .x11 = some (c.a.input))
    (in2 : t.regs.get? .x12 = some (c.frame+48)) :
    ∃ u, Segment c.base c.caller t (searchCallEvents c) u ∧ Held c p s u ∧ SearchSite c u ∧
    Untouched c.a (view p t) (view p u) ∧ Beyond c (view p t) (view p u) := by
  have l : Live c p s t 7 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  obtain ⟨call,stable⟩ := transferSearch e l
  let u := enterSearch c.base t
  have run : Recorded c (event c.base 7) t u := call.recorded rfl
  have site : SearchSite c u := by
    refine ⟨read_put _ _ _,?_,?_,?_,?_,?_⟩
    · simp (disch := decide) only [u,enterSearch_other,h.stack]
    · unfold u enterSearch
      rw [read_put_other _ _ _ _ (by decide),read_put,linkSearch]
      rfl
    all_goals simp (disch := decide) only [u,enterSearch_other,in0,in1,in2]
  exact ⟨u,run (.done _),⟨stable,h.frame,h.saved⟩,site,fun _ _ => rfl,fun _ _ => rfl⟩

theorem toReason (e : Boundary c p s) (h : At c p s t (c.base+88))
    (in0 : t.regs.get? .x10 = some ((c.a.input + 8)))
    (in1 : t.regs.get? .x11 = some (c.frame+40)) :
    ∃ u, Segment c.base c.caller t (reasonCallEvents c) u ∧ Held c p s u ∧ ReasonSite c u ∧
    Untouched c.a (view p t) (view p u) ∧ Beyond c (view p t) (view p u) := by
  have l : Live c p s t 22 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  obtain ⟨call,stable⟩ := transferReason e l
  let u := enterReason c.base t
  have run : Recorded c (event c.base 22) t u := call.recorded rfl
  have site : ReasonSite c u := by
    refine ⟨read_put _ _ _,?_,?_,?_,?_⟩
    · simp (disch := decide) only [u,enterReason_other,h.stack]
    · unfold u enterReason
      rw [read_put_other _ _ _ _ (by decide),read_put,linkReason]
      rfl
    all_goals simp (disch := decide) only [u,enterReason_other,in0,in1]
  exact ⟨u,run (.done _),⟨stable,h.frame,h.saved⟩,site,fun _ _ => rfl,fun _ _ => rfl⟩

theorem toTeardown (e : Boundary c p s) (h : At c p s t (c.base+108))
    (in0 : t.regs.get? .x10 = some (c.a.state))
    (in1 : t.regs.get? .x11 = some (c.frame+40))
    (in2 : t.regs.get? .x12 = some (c.a.actions))
    (in3 : t.regs.get? .x13 = some (c.a.now)) :
    ∃ u, Segment c.base c.caller t (teardownCallEvents c) u ∧ Held c p s u ∧ TeardownSite c u ∧
    Untouched c.a (view p t) (view p u) ∧ Beyond c (view p t) (view p u) := by
  have l : Live c p s t 27 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  obtain ⟨call,stable⟩ := transferTeardown e l
  let u := enterTeardown c.base t
  have run : Recorded c (event c.base 27) t u := call.recorded rfl
  have site : TeardownSite c u := by
    refine ⟨read_put _ _ _,?_,?_,?_,?_,?_,?_⟩
    · simp (disch := decide) only [u,enterTeardown_other,h.stack]
    · unfold u enterTeardown
      rw [read_put_other _ _ _ _ (by decide),read_put,linkTeardown]
      rfl
    all_goals simp (disch := decide) only [u,enterTeardown_other,in0,in1,in2,in3]
  exact ⟨u,run (.done _),⟨stable,h.frame,h.saved⟩,site,fun _ _ => rfl,fun _ _ => rfl⟩

theorem toRelease (e : Boundary c p s) (h : At c p s t (c.base+120))
    (in0 : t.regs.get? .x10 = some (c.a.state))
    (in1 : t.regs.get? .x11 = some (c.frame+48)) :
    ∃ u, Segment c.base c.caller t (releaseCallEvents c) u ∧ Held c p s u ∧ ReleaseSite c u ∧
    Untouched c.a (view p t) (view p u) ∧ Beyond c (view p t) (view p u) := by
  have l : Live c p s t 30 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  obtain ⟨call,stable⟩ := transferRelease e l
  let u := enterRelease c.base t
  have run : Recorded c (event c.base 30) t u := call.recorded rfl
  have site : ReleaseSite c u := by
    refine ⟨read_put _ _ _,?_,?_,?_,?_⟩
    · simp (disch := decide) only [u,enterRelease_other,h.stack]
    · unfold u enterRelease
      rw [read_put_other _ _ _ _ (by decide),read_put,linkRelease]
      rfl
    all_goals simp (disch := decide) only [u,enterRelease_other,in0,in1]
  exact ⟨u,run (.done _),⟨stable,h.frame,h.saved⟩,site,fun _ _ => rfl,fun _ _ => rfl⟩


end Libp2p.QDialFailed.RISCV64
