import Proofs.OnDisconnectRISCV64Shield
import Models.OnDisconnectRISCV64Sites
import Proofs.OnDisconnectRISCV64Jump
noncomputable section

namespace Libp2p.OnDisconnect.RISCV64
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

theorem toOther (e : Boundary c p s) (h : At c p s t (c.base+112))
    (in0 : t.regs.get? .x10 = some (c.a.state))
    (in1 : t.regs.get? .x11 = some (c.frame+64))
    (in2 : t.regs.get? .x12 = some (c.frame+80)) :
    ∃ u, Segment c.base c.caller t (otherCallEvents c) u ∧ Held c p s u ∧ OtherSite c u ∧
    Untouched c.a (view p t) (view p u) ∧ Beyond c (view p t) (view p u) := by
  have l : Live c p s t 28 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  obtain ⟨call,stable⟩ := transferOther e l
  let u := enterOther c.base t
  have run : Recorded c (event c.base 28) t u := call.recorded rfl
  have site : OtherSite c u := by
    refine ⟨read_put _ _ _,?_,?_,?_,?_,?_⟩
    · simp (disch := decide) only [u,enterOther_other,h.stack]
    · unfold u enterOther
      rw [read_put_other _ _ _ _ (by decide),read_put,linkOther]
      rfl
    all_goals simp (disch := decide) only [u,enterOther_other,in0,in1,in2]
  exact ⟨u,run (.done _),⟨stable,h.frame,h.saved⟩,site,fun _ _ => rfl,fun _ _ => rfl⟩

theorem toClose (e : Boundary c p s) (h : At c p s t (c.base+148))
    (in0 : t.regs.get? .x10 = some (c.a.state))
    (in1 : t.regs.get? .x11 = some (c.frame+40))
    (in2 : t.regs.get? .x12 = some (c.a.actions))
    (in3 : t.regs.get? .x13 = some (c.a.now)) :
    ∃ u, Segment c.base c.caller t (closeCallEvents c) u ∧ Held c p s u ∧ CloseSite c u ∧
    Untouched c.a (view p t) (view p u) ∧ Beyond c (view p t) (view p u) := by
  have l : Live c p s t 37 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  obtain ⟨call,stable⟩ := transferClose e l
  let u := enterClose c.base t
  have run : Recorded c (event c.base 37) t u := call.recorded rfl
  have site : CloseSite c u := by
    refine ⟨read_put _ _ _,?_,?_,?_,?_,?_,?_⟩
    · simp (disch := decide) only [u,enterClose_other,h.stack]
    · unfold u enterClose
      rw [read_put_other _ _ _ _ (by decide),read_put,linkClose]
      rfl
    all_goals simp (disch := decide) only [u,enterClose_other,in0,in1,in2,in3]
  exact ⟨u,run (.done _),⟨stable,h.frame,h.saved⟩,site,fun _ _ => rfl,fun _ _ => rfl⟩


end Libp2p.OnDisconnect.RISCV64
