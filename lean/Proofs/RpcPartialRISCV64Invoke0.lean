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

theorem toNextField (e : Boundary c p s) (h : At c p s t (c.base+180))
    (in0 : t.regs.get? .x10 = some (x))
    (in1 : t.regs.get? .x11 = some (c.frame+144)) :
    ∃ u, Segment c.base c.caller t (nextFieldCallEvents c) u ∧ Held c p s u ∧ NextFieldSite c x u ∧
    Untouched c.a (view p t) (view p u) ∧ Beyond c (view p t) (view p u) := by
  have l : Live c p s t 45 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  obtain ⟨call,stable⟩ := transferNextField e l
  let u := enterNextField c.base t
  have run : Recorded c (event c.base 45) t u := call.recorded rfl
  have site : NextFieldSite c x u := by
    refine ⟨read_put _ _ _,?_,?_,?_,?_⟩
    · simp (disch := decide) only [u,enterNextField_other,h.stack]
    · unfold u enterNextField
      rw [read_put_other _ _ _ _ (by decide),read_put,linkNextField]
      rfl
    all_goals simp (disch := decide) only [u,enterNextField_other,in0,in1]
  exact ⟨u,run (.done _),⟨stable,h.frame,h.saved⟩,site,fun _ _ => rfl,fun _ _ => rfl⟩

theorem toDigest (e : Boundary c p s) (h : At c p s t (c.base+416))
    (in0 : t.regs.get? .x10 = some (c.frame+208))
    (in1 : t.regs.get? .x11 = some (c.frame+192))
    (in2 : t.regs.get? .x12 = some (c.frame+200)) :
    ∃ u, Segment c.base c.caller t (digestCallEvents c) u ∧ Held c p s u ∧ DigestSite c u ∧
    Untouched c.a (view p t) (view p u) ∧ Beyond c (view p t) (view p u) := by
  have l : Live c p s t 104 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  obtain ⟨call,stable⟩ := transferDigest e l
  let u := enterDigest c.base t
  have run : Recorded c (event c.base 104) t u := call.recorded rfl
  have site : DigestSite c u := by
    refine ⟨read_put _ _ _,?_,?_,?_,?_,?_⟩
    · simp (disch := decide) only [u,enterDigest_other,h.stack]
    · unfold u enterDigest
      rw [read_put_other _ _ _ _ (by decide),read_put,linkDigest]
      rfl
    all_goals simp (disch := decide) only [u,enterDigest_other,in0,in1,in2]
  exact ⟨u,run (.done _),⟨stable,h.frame,h.saved⟩,site,fun _ _ => rfl,fun _ _ => rfl⟩


end Libp2p.RpcPartial.RISCV64
