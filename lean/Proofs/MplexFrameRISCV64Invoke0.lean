import Proofs.MplexFrameRISCV64Shield
import Models.MplexFrameRISCV64Sites
import Proofs.MplexFrameRISCV64Jump
noncomputable section

set_option maxRecDepth 100000
set_option maxHeartbeats 220000000
namespace Libp2p.MplexFrame.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

variable {p : Mapping} {c : Call} {s t u : Machine} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false

theorem toFind (e : Boundary c p s) (h : At c p s t (c.base+140))
    (in0 : t.regs.get? .x10 = some (c.a.state))
    (in1 : t.regs.get? .x11 = some (c.frame+64))
    (in2 : t.regs.get? .x12 = some (c.frame+88)) :
    ∃ u, Segment c.base c.caller t (findCallEvents c) u ∧ Held c p s u ∧ FindSite c u ∧
    Untouched c.a (view p t) (view p u) ∧ Beyond c (view p t) (view p u) := by
  have l : Live c p s t 35 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  obtain ⟨call,stable⟩ := transferFind e l
  let u := enterFind c.base t
  have run : Recorded c (event c.base 35) t u := call.recorded rfl
  have site : FindSite c u := by
    refine ⟨read_put _ _ _,?_,?_,?_,?_,?_⟩
    · simp (disch := decide) only [u,enterFind_other,h.stack]
    · unfold u enterFind
      rw [read_put_other _ _ _ _ (by decide),read_put,linkFind]
      rfl
    all_goals simp (disch := decide) only [u,enterFind_other,in0,in1,in2]
  exact ⟨u,run (.done _),⟨stable,h.frame,h.saved⟩,site,fun _ _ => rfl,fun _ _ => rfl⟩

theorem toCreate (e : Boundary c p s) (h : At c p s t (c.base+188))
    (in0 : t.regs.get? .x10 = some (c.a.state))
    (in1 : t.regs.get? .x11 = some (c.frame+64))
    (in2 : t.regs.get? .x12 = some (c.frame+88)) :
    ∃ u, Segment c.base c.caller t (createCallEvents c) u ∧ Held c p s u ∧ CreateSite c u ∧
    Untouched c.a (view p t) (view p u) ∧ Beyond c (view p t) (view p u) := by
  have l : Live c p s t 47 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  obtain ⟨call,stable⟩ := transferCreate e l
  let u := enterCreate c.base t
  have run : Recorded c (event c.base 47) t u := call.recorded rfl
  have site : CreateSite c u := by
    refine ⟨read_put _ _ _,?_,?_,?_,?_,?_⟩
    · simp (disch := decide) only [u,enterCreate_other,h.stack]
    · unfold u enterCreate
      rw [read_put_other _ _ _ _ (by decide),read_put,linkCreate]
      rfl
    all_goals simp (disch := decide) only [u,enterCreate_other,in0,in1,in2]
  exact ⟨u,run (.done _),⟨stable,h.frame,h.saved⟩,site,fun _ _ => rfl,fun _ _ => rfl⟩

theorem toReset (e : Boundary c p s) (h : At c p s t (c.base+244))
    (in0 : t.regs.get? .x10 = some (c.a.connection+1632))
    (in1 : t.regs.get? .x11 = some (c.frame+64)) :
    ∃ u, Segment c.base c.caller t (resetCallEvents c) u ∧ Held c p s u ∧ ResetSite c u ∧
    Untouched c.a (view p t) (view p u) ∧ Beyond c (view p t) (view p u) := by
  have l : Live c p s t 61 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  obtain ⟨call,stable⟩ := transferReset e l
  let u := enterReset c.base t
  have run : Recorded c (event c.base 61) t u := call.recorded rfl
  have site : ResetSite c u := by
    refine ⟨read_put _ _ _,?_,?_,?_,?_⟩
    · simp (disch := decide) only [u,enterReset_other,h.stack]
    · unfold u enterReset
      rw [read_put_other _ _ _ _ (by decide),read_put,linkReset]
      rfl
    all_goals simp (disch := decide) only [u,enterReset_other,in0,in1]
  exact ⟨u,run (.done _),⟨stable,h.frame,h.saved⟩,site,fun _ _ => rfl,fun _ _ => rfl⟩


end Libp2p.MplexFrame.RISCV64
