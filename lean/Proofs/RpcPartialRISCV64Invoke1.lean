import Proofs.RpcPartialRISCV64Shield
import Models.RpcPartialRISCV64Sites
import Proofs.RpcPartialRISCV64Jump
noncomputable section

namespace Libp2p.RpcPartial.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

variable {p : Mapping} {c : Call} {s t u : Machine} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false

theorem toFind (e : Boundary c p s) (h : At c p s t (c.base+432))
    (in0 : t.regs.get? .x10 = some (c.a.state))
    (in1 : t.regs.get? .x11 = some (c.frame+192))
    (in2 : t.regs.get? .x12 = some (c.frame+464)) :
    ∃ u, Segment c.base c.caller t (findCallEvents c) u ∧ Held c p s u ∧ FindSite c u ∧
    Untouched c.a (view p t) (view p u) ∧ Beyond c (view p t) (view p u) := by
  have l : Live c p s t 108 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  obtain ⟨call,stable⟩ := transferFind e l
  let u := enterFind c.base t
  have run : Recorded c (event c.base 108) t u := call.recorded rfl
  have site : FindSite c u := by
    refine ⟨read_put _ _ _,?_,?_,?_,?_,?_⟩
    · simp (disch := decide) only [u,enterFind_other,h.stack]
    · unfold u enterFind
      rw [read_put_other _ _ _ _ (by decide),read_put,linkFind]
      rfl
    all_goals simp (disch := decide) only [u,enterFind_other,in0,in1,in2]
  exact ⟨u,run (.done _),⟨stable,h.frame,h.saved⟩,site,fun _ _ => rfl,fun _ _ => rfl⟩

theorem toReserve (e : Boundary c p s) (h : At c p s t (c.base+612))
    (in0 : t.regs.get? .x10 = some (c.a.actions))
    (in1 : t.regs.get? .x11 = some (c.frame+472)) :
    ∃ u, Segment c.base c.caller t (reserveCallEvents c) u ∧ Held c p s u ∧ ReserveSite c u ∧
    Untouched c.a (view p t) (view p u) ∧ Beyond c (view p t) (view p u) := by
  have l : Live c p s t 153 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  obtain ⟨call,stable⟩ := transferReserve e l
  let u := enterReserve c.base t
  have run : Recorded c (event c.base 153) t u := call.recorded rfl
  have site : ReserveSite c u := by
    refine ⟨read_put _ _ _,?_,?_,?_,?_⟩
    · simp (disch := decide) only [u,enterReserve_other,h.stack]
    · unfold u enterReserve
      rw [read_put_other _ _ _ _ (by decide),read_put,linkReserve]
      rfl
    all_goals simp (disch := decide) only [u,enterReserve_other,in0,in1]
  exact ⟨u,run (.done _),⟨stable,h.frame,h.saved⟩,site,fun _ _ => rfl,fun _ _ => rfl⟩


end Libp2p.RpcPartial.RISCV64
