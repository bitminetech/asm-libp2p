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

theorem toKill (e : Boundary c p s) (h : At c p s t (c.base+352))
    (in0 : t.regs.get? .x10 = some (c.a.state))
    (in1 : t.regs.get? .x11 = some (c.frame+64))
    (in2 : t.regs.get? .x12 = some (c.a.actions)) :
    ∃ u, Segment c.base c.caller t (killCallEvents c) u ∧ Held c p s u ∧ KillSite c u ∧
    Untouched c.a (view p t) (view p u) ∧ Beyond c (view p t) (view p u) := by
  have l : Live c p s t 88 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  obtain ⟨call,stable⟩ := transferKill e l
  let u := enterKill c.base t
  have run : Recorded c (event c.base 88) t u := call.recorded rfl
  have site : KillSite c u := by
    refine ⟨read_put _ _ _,?_,?_,?_,?_,?_⟩
    · simp (disch := decide) only [u,enterKill_other,h.stack]
    · unfold u enterKill
      rw [read_put_other _ _ _ _ (by decide),read_put,linkKill]
      rfl
    all_goals simp (disch := decide) only [u,enterKill_other,in0,in1,in2]
  exact ⟨u,run (.done _),⟨stable,h.frame,h.saved⟩,site,fun _ _ => rfl,fun _ _ => rfl⟩

theorem toSearch (e : Boundary c p s) (h : At c p s t (c.base+448))
    (in0 : t.regs.get? .x10 = some (c.a.state))
    (in1 : t.regs.get? .x11 = some (c.frame+64))
    (in2 : t.regs.get? .x12 = some (c.frame+80)) :
    ∃ u, Segment c.base c.caller t (searchCallEvents c) u ∧ Held c p s u ∧ SearchSite c u ∧
    Untouched c.a (view p t) (view p u) ∧ Beyond c (view p t) (view p u) := by
  have l : Live c p s t 112 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  obtain ⟨call,stable⟩ := transferSearch e l
  let u := enterSearch c.base t
  have run : Recorded c (event c.base 112) t u := call.recorded rfl
  have site : SearchSite c u := by
    refine ⟨read_put _ _ _,?_,?_,?_,?_,?_⟩
    · simp (disch := decide) only [u,enterSearch_other,h.stack]
    · unfold u enterSearch
      rw [read_put_other _ _ _ _ (by decide),read_put,linkSearch]
      rfl
    all_goals simp (disch := decide) only [u,enterSearch_other,in0,in1,in2]
  exact ⟨u,run (.done _),⟨stable,h.frame,h.saved⟩,site,fun _ _ => rfl,fun _ _ => rfl⟩

theorem toRestart (e : Boundary c p s) (h : At c p s t (c.base+568))
    (in0 : t.regs.get? .x10 = some (c.a.state))
    (in1 : t.regs.get? .x11 = some (c.frame+64)) :
    ∃ u, Segment c.base c.caller t (restartCallEvents c) u ∧ Held c p s u ∧ RestartSite c u ∧
    Untouched c.a (view p t) (view p u) ∧ Beyond c (view p t) (view p u) := by
  have l : Live c p s t 142 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  obtain ⟨call,stable⟩ := transferRestart e l
  let u := enterRestart c.base t
  have run : Recorded c (event c.base 142) t u := call.recorded rfl
  have site : RestartSite c u := by
    refine ⟨read_put _ _ _,?_,?_,?_,?_⟩
    · simp (disch := decide) only [u,enterRestart_other,h.stack]
    · unfold u enterRestart
      rw [read_put_other _ _ _ _ (by decide),read_put,linkRestart]
      rfl
    all_goals simp (disch := decide) only [u,enterRestart_other,in0,in1]
  exact ⟨u,run (.done _),⟨stable,h.frame,h.saved⟩,site,fun _ _ => rfl,fun _ _ => rfl⟩


end Libp2p.ConnTeardown.RISCV64
