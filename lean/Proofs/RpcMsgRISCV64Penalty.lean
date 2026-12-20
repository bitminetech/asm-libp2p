import Proofs.RpcMsgRISCV64InvalidABI
noncomputable section

namespace Libp2p.RpcMsg.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

variable {p : Mapping} {c : Call} {s t u : Machine} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false

variable {pos : Nat} {f : Fields}


theorem penalize (e : Boundary c p s) (env : InvalidEnvironment c p s)
    (i : Nat) (hi : i < c.a.q.entries.length) (h : Held c p s t) (site : InvalidSite c t)
    (data : ScoreInvalid.Inputs (view p t).read64 c.a.state (c.frame+96) (score c.a.q i)) :
    ∃ u es, InvalidRun c p i t u es ∧ At c p s u (c.base+544) ∧
      (view p u) = ScoreInvalid.reference .riscv64 Arm64.Memory.write64 c.a.state (score c.a.q i) (view p t) := by
  have entry := env i hi (scoreValid e.geometry hi) t h.stable h.frame site data
  have edit := scoreCell e.geometry hi

  obtain ⟨es,u,run,abi,post,foot,_⟩ := ScoreInvalid.RISCV64.verified entry
  have raw : u.mem = (ScoreInvalid.reference .riscv64 (storeWord p) c.a.state (score c.a.q i) t).mem :=
    post.1
  have frame : Same c p s u := by
    intro x ord no
    rw [raw,ScoreInvalid.reference]
    split
    · exact Same.store e h.frame (.inr edit) _ x ord no
    · exact h.frame x ord no
  have mem : view p u = ScoreInvalid.reference .riscv64 Arm64.Memory.write64 c.a.state (score c.a.q i) (view p t) := by
    rw [viewEq raw]
    unfold ScoreInvalid.reference
    split
    · exact writeView e _ _ _
    · rfl
  have beyond : Beyond c (view p t) (view p u) := by
    rw [mem,ScoreInvalid.reference]
    split
    · exact fun x no => Except.store _ _ _ x (fun hx => no (.inr (edit _ hx)))
    · exact fun _ _ => rfl
  have saved := Slots.keep e h.saved beyond

  exact ⟨u,es,⟨entry,site,run⟩,⟨⟨chainStable h.stable (resumeScore e i hi abi post foot),frame,saved⟩,
    abi.2.1,abi.2.2.1⟩,mem⟩

end Libp2p.RpcMsg.RISCV64
