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

theorem toChoose (e : Boundary c p s) (h : At c p s t (c.base+316))
    (in0 : t.regs.get? .x10 = some (c.a.state))
    (in1 : t.regs.get? .x11 = some (c.frame+64))
    (in2 : t.regs.get? .x12 = some (c.frame+88)) :
    ∃ u, Segment c.base c.caller t (chooseCallEvents c) u ∧ Held c p s u ∧ ChooseSite c u ∧
    Untouched c.a (view p t) (view p u) ∧ Beyond c (view p t) (view p u) := by
  have l : Live c p s t 79 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  obtain ⟨call,stable⟩ := transferChoose e l
  let u := enterChoose c.base t
  have run : Recorded c (event c.base 79) t u := call.recorded rfl
  have site : ChooseSite c u := by
    refine ⟨read_put _ _ _,?_,?_,?_,?_,?_⟩
    · simp (disch := decide) only [u,enterChoose_other,h.stack]
    · unfold u enterChoose
      rw [read_put_other _ _ _ _ (by decide),read_put,linkChoose]
      rfl
    all_goals simp (disch := decide) only [u,enterChoose_other,in0,in1,in2]
  exact ⟨u,run (.done _),⟨stable,h.frame,h.saved⟩,site,fun _ _ => rfl,fun _ _ => rfl⟩

theorem toSlotIndex (e : Boundary c p s) (h : At c p s t (c.base+364))
    (in0 : t.regs.get? .x10 = some (c.a.state))
    (in1 : t.regs.get? .x11 = some (c.frame+88))
    (in2 : t.regs.get? .x12 = some (c.frame+96)) :
    ∃ u, Segment c.base c.caller t (slotIndexCallEvents c) u ∧ Held c p s u ∧ SlotIndexSite c u ∧
    Untouched c.a (view p t) (view p u) ∧ Beyond c (view p t) (view p u) := by
  have l : Live c p s t 91 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  obtain ⟨call,stable⟩ := transferSlotIndex e l
  let u := enterSlotIndex c.base t
  have run : Recorded c (event c.base 91) t u := call.recorded rfl
  have site : SlotIndexSite c u := by
    refine ⟨read_put _ _ _,?_,?_,?_,?_,?_⟩
    · simp (disch := decide) only [u,enterSlotIndex_other,h.stack]
    · unfold u enterSlotIndex
      rw [read_put_other _ _ _ _ (by decide),read_put,linkSlotIndex]
      rfl
    all_goals simp (disch := decide) only [u,enterSlotIndex_other,in0,in1,in2]
  exact ⟨u,run (.done _),⟨stable,h.frame,h.saved⟩,site,fun _ _ => rfl,fun _ _ => rfl⟩


end Libp2p.YamuxFrame.RISCV64
