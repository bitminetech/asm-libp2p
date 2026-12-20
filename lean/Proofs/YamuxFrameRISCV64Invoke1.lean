import Proofs.YamuxFrameRISCV64Shield
import Models.YamuxFrameRISCV64Sites
import Proofs.YamuxFrameRISCV64Jump
noncomputable section

namespace Libp2p.YamuxFrame.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

variable {p : Mapping} {c : Call} {s t u : Machine} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false

theorem toFinishFrame (e : Boundary c p s) (h : At c p s t (c.base+788))
    (in0 : t.regs.get? .x10 = some (c.a.state))
    (in1 : t.regs.get? .x11 = some (c.frame+64))
    (in2 : t.regs.get? .x12 = some (c.a.actions)) :
    ∃ u, Segment c.base c.caller t (finishFrameCallEvents c) u ∧ Held c p s u ∧ FinishFrameSite c u ∧
    Untouched c.a (view p t) (view p u) ∧ Beyond c (view p t) (view p u) := by
  have l : Live c p s t 197 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  obtain ⟨call,stable⟩ := transferFinishFrame e l
  let u := enterFinishFrame c.base t
  have run : Recorded c (event c.base 197) t u := call.recorded rfl
  have site : FinishFrameSite c u := by
    refine ⟨read_put _ _ _,?_,?_,?_,?_,?_⟩
    · simp (disch := decide) only [u,enterFinishFrame_other,h.stack]
    · unfold u enterFinishFrame
      rw [read_put_other _ _ _ _ (by decide),read_put,linkFinishFrame]
      rfl
    all_goals simp (disch := decide) only [u,enterFinishFrame_other,in0,in1,in2]
  exact ⟨u,run (.done _),⟨stable,h.frame,h.saved⟩,site,fun _ _ => rfl,fun _ _ => rfl⟩

theorem toFail (e : Boundary c p s) (h : At c p s t (c.base+996))
    (in0 : t.regs.get? .x10 = some (c.a.state))
    (in1 : t.regs.get? .x11 = some (c.a.input))
    (in2 : t.regs.get? .x12 = some (c.a.actions))
    (in3 : t.regs.get? .x13 = some (c.a.now)) :
    ∃ u, Segment c.base c.caller t (failCallEvents c) u ∧ Held c p s u ∧ FailSite c u ∧
    Untouched c.a (view p t) (view p u) ∧ Beyond c (view p t) (view p u) := by
  have l : Live c p s t 249 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  obtain ⟨call,stable⟩ := transferFail e l
  let u := enterFail c.base t
  have run : Recorded c (event c.base 249) t u := call.recorded rfl
  have site : FailSite c u := by
    refine ⟨read_put _ _ _,?_,?_,?_,?_,?_,?_⟩
    · simp (disch := decide) only [u,enterFail_other,h.stack]
    · unfold u enterFail
      rw [read_put_other _ _ _ _ (by decide),read_put,linkFail]
      rfl
    all_goals simp (disch := decide) only [u,enterFail_other,in0,in1,in2,in3]
  exact ⟨u,run (.done _),⟨stable,h.frame,h.saved⟩,site,fun _ _ => rfl,fun _ _ => rfl⟩


end Libp2p.YamuxFrame.RISCV64
