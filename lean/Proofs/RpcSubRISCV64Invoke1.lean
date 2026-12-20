import Proofs.RpcSubRISCV64Shield
import Models.RpcSubRISCV64Sites
import Proofs.RpcSubRISCV64Jump
noncomputable section

namespace Libp2p.RpcSub.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

variable {p : Mapping} {c : Call} {s t u : Machine} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false

theorem toFind (e : Boundary c p s) (h : At c p s t (c.base+400))
    (in0 : t.regs.get? .x10 = some (c.a.state))
    (in1 : t.regs.get? .x11 = some (c.frame+192))
    (in2 : t.regs.get? .x12 = some (c.frame+464)) :
    ∃ u, Segment c.base c.caller t (findCallEvents c) u ∧ Held c p s u ∧ FindSite c u ∧
    Untouched c.a (view p t) (view p u) ∧ Beyond c (view p t) (view p u) := by
  have l : Live c p s t 100 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  obtain ⟨call,stable⟩ := transferFind e l
  let u := enterFind c.base t
  have run : Recorded c (event c.base 100) t u := call.recorded rfl
  have site : FindSite c u := by
    refine ⟨read_put _ _ _,?_,?_,?_,?_,?_⟩
    · simp (disch := decide) only [u,enterFind_other,h.stack]
    · unfold u enterFind
      rw [read_put_other _ _ _ _ (by decide),read_put,linkFind]
      rfl
    all_goals simp (disch := decide) only [u,enterFind_other,in0,in1,in2]
  exact ⟨u,run (.done _),⟨stable,h.frame,h.saved⟩,site,fun _ _ => rfl,fun _ _ => rfl⟩

theorem toNotify (e : Boundary c p s) (h : At c p s t (c.base+580))
    (in0 : t.regs.get? .x10 = some (c.a.actions))
    (in1 : t.regs.get? .x11 = some (c.frame+176))
    (in2 : t.regs.get? .x12 = some (c.frame+48)) :
    ∃ u, Segment c.base c.caller t (notifyCallEvents c) u ∧ Held c p s u ∧ NotifySite c u ∧
    Untouched c.a (view p t) (view p u) ∧ Beyond c (view p t) (view p u) := by
  have l : Live c p s t 145 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  obtain ⟨call,stable⟩ := transferNotify e l
  let u := enterNotify c.base t
  have run : Recorded c (event c.base 145) t u := call.recorded rfl
  have site : NotifySite c u := by
    refine ⟨read_put _ _ _,?_,?_,?_,?_,?_⟩
    · simp (disch := decide) only [u,enterNotify_other,h.stack]
    · unfold u enterNotify
      rw [read_put_other _ _ _ _ (by decide),read_put,linkNotify]
      rfl
    all_goals simp (disch := decide) only [u,enterNotify_other,in0,in1,in2]
  exact ⟨u,run (.done _),⟨stable,h.frame,h.saved⟩,site,fun _ _ => rfl,fun _ _ => rfl⟩


end Libp2p.RpcSub.RISCV64
