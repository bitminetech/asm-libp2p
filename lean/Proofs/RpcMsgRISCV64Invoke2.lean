import Proofs.RpcMsgRISCV64Shield
import Models.RpcMsgRISCV64Sites
import Proofs.RpcMsgRISCV64Jump
noncomputable section

namespace Libp2p.RpcMsg.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

variable {p : Mapping} {c : Call} {s t u : Machine} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false

theorem toAlloc (e : Boundary c p s) (h : At c p s t (c.base+700))
    (in0 : t.regs.get? .x10 = some (c.a.state))
    (in1 : t.regs.get? .x11 = some (c.frame+80))
    (in2 : t.regs.get? .x12 = some (c.frame+472)) :
    ∃ u, Segment c.base c.caller t (allocCallEvents c) u ∧ Held c p s u ∧ AllocSite c u ∧
    Untouched c.a (view p t) (view p u) ∧ Beyond c (view p t) (view p u) := by
  have l : Live c p s t 175 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  obtain ⟨call,stable⟩ := transferAlloc e l
  let u := enterAlloc c.base t
  have run : Recorded c (event c.base 175) t u := call.recorded rfl
  have site : AllocSite c u := by
    refine ⟨read_put _ _ _,?_,?_,?_,?_,?_⟩
    · simp (disch := decide) only [u,enterAlloc_other,h.stack]
    · unfold u enterAlloc
      rw [read_put_other _ _ _ _ (by decide),read_put,linkAlloc]
      rfl
    all_goals simp (disch := decide) only [u,enterAlloc_other,in0,in1,in2]
  exact ⟨u,run (.done _),⟨stable,h.frame,h.saved⟩,site,fun _ _ => rfl,fun _ _ => rfl⟩


end Libp2p.RpcMsg.RISCV64
