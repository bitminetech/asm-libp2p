import Proofs.OnAppScoreRISCV64Execution

noncomputable section
namespace Libp2p.OnAppScore.RISCV64
set_option maxRecDepth 14000
set_option maxHeartbeats 6200000
open LeanRV64D LeanRV64D.Functions
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Handle.RISCV64 (Machine)
open MplexHeader.RISCV64 (Outside physicalApart)
open VarintLength.RISCV64 (address_offset region_contains_offset applyPeerWrites applyPeerWrites_regs)
variable [placement : Placement] [peerPlacement : Peer.RISCV64.Placement]

theorem authorized {c : Call} {p : Mapping} {s : Machine} (entry : Entry c p s)
    (e : Event) (member : e ∈ trace c p s) (a : Address) (width : Nat)
    (data : (e.exposed c p s).data = some (a, width)) :
    (width = 8 ∧ c.readable a) ∨ (width = 4 ∧ Span c.state a 4) := by
  cases e with
  | inner event =>
    have nested : event ∈ Peer.RISCV64.trace (child c p s) p s := by simpa [trace] using member
    obtain ⟨t,_,pre⟩ := setup entry.1 entry.2
    have valid : Peer.RISCV64.Entry (child c p s) p t :=
      ⟨pre.boundary entry.1,pre.loaded.peer,pre.loaded.slot⟩
    rw [pre.trace_same entry.1] at nested
    obtain ⟨_,_,_,_,inside⟩ := Peer.RISCV64.equal.memorySafety _ _ _ valid
    rcases inside event nested a width data with ⟨w,h⟩ | ⟨w,_,_,span⟩
    · refine .inl ⟨w,?_⟩
      rcases h with read | frame | out
      · exact childReadable entry.1.geometry read
      · exact .inl (childFrameWord frame)
      · rw [out]; exact .inl (frame_word c 2)
    · exact .inr ⟨w,span⟩
  | wrapper i =>
    have hitAt (site : i.val = 12) : c.score p s ≠ 0#64 := by
      intro miss
      have choices : i ∈ beforeCall ∨ i ∈ afterCall c p s := by simpa [trace] using member
      simp [beforeCall,afterCall,selection,miss,Fin.ext_iff,site] at choices
      exact (by decide : ¬ _) choices
    obtain ⟨n,fit⟩ := i
    have cases' : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 ∨ n = 16 := by omega
    rcases cases' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp only [Event.exposed,wrapperEvent, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at data
    all_goals obtain ⟨rfl,rfl⟩ := data
    all_goals refine .inl ⟨rfl,?_⟩
    · exact .inl (frame_word c 3)
    · exact .inl (by simpa using frame_word c 0)
    · exact .inl (frame_word c 1)
    · exact .inl (frame_word c 2)
    · exact .inl (by simpa using frame_word c 0)
    · exact .inl (frame_word c 1)
    · exact .inr (.inr (.inl rfl))
    · exact .inr (.inr (.inr (hit_bounds entry.1 (hitAt rfl))))
    · exact .inl (frame_word c 3)

end Libp2p.OnAppScore.RISCV64
