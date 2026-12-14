import Proofs.OnAppScoreRISCV64Trace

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

open VarintLength.RISCV64 (patchWord)
open MplexHeader.RISCV64 (mapped_saved_word)

theorem result_written {c : Call} {p : Mapping} {s tmp final : Machine} (b : Boundary c p s)
    (status : final.regs.get? .x10 = some 0#64) (frame : Outside p s tmp [c.stack])
    (effect : final.mem = (writeScore c p s tmp).mem) : Result c p s final := by
  refine ⟨status, ⟨tmp,frame,effect⟩, ?_⟩
  intro off bits updateAt
  have bounds := update_in_state b.geometry _ _ updateAt
  refine ⟨bounds.2.1,?_⟩
  unfold update at updateAt
  dsimp only at updateAt
  split at updateAt
  · contradiction
  · rename_i live
    obtain ⟨rfl,rfl⟩ := Option.some.inj updateAt
    let index := Peer.lookup c.geometry (c.header p s) (c.handle p s)
    have fit : index < 2^64 := by
      have limit : c.node.toNat + c.extent ≤ 2^64 := b.stateValid
      have inside : index + fieldOffset + 8 ≤ c.extent := bounds.2.1
      omega
    have hit : c.score p s ≠ 0#64 := by
      intro miss; apply live
      have exactNat := congrArg BitVec.toNat miss
      change (BitVec.ofNat 64 index).toNat = 0 at exactNat
      rwa [BitVec.toNat_ofNat,Nat.mod_eq_of_lt fit] at exactNat
    have view : p.view final = p.view (writeScore c p s tmp) := by
      simp only [Discv5.RISCV64.LinuxRAM.Placement.view,effect]
    have addr : c.node + BitVec.ofNat 64 (index + fieldOffset) = c.scoreAddress p s := by
      rw [BitVec.ofNat_add,← BitVec.add_assoc]; rfl
    rw [view,writeScore,if_neg hit,addr]
    exact mapped_saved_word _ _ _ _ (b.contiguous _ (.inr ⟨hit,rfl⟩))

theorem execution {c : Call} {p : Mapping} {s : Machine} (e : Entry c p s) :
    ∃ final, ClosedExecution c p s (trace c p s) s final ∧ Stable p s final ∧
      final.regs.get? .PC = some c.caller ∧ final.regs.get? .x1 = some c.caller ∧
      final.regs.get? .x2 = some c.sp ∧ Result c p s final := by
  obtain ⟨t, start, pre⟩ := setup e.1 e.2
  obtain ⟨u, call, resumed⟩ := invoke_peer e.1 e.2 pre
  obtain ⟨final, finish, st, pc, ra, sp, status, effect⟩ := suffix e.1 resumed
  have tail := finish.asClosed e.1 (.done final pc)
  rw [List.append_nil] at tail
  rw [← pre.trace_same e.1] at call
  exact ⟨final, start.asClosed e.1 (liftPeer e.1 call tail), st, pc, ra, sp,
    result_written e.1 status resumed.outside effect⟩

theorem public_trace {c : Call} {p q : Mapping} {s t : Machine} (b : Boundary c p s)
    (handle : c.handle p s = c.handle q t) (header : sameHeader c p q s t) :
    (trace c p s).map (Event.exposed c p s) = (trace c q t).map (Event.exposed c q t) := by
  obtain ⟨raw,score⟩ := lookup_same handle header
  have call : child c p s = child c q t := by simp only [child,raw]
  have site : afterCall c p s = afterCall c q t := by simp only [afterCall, selection,score]
  have same (e : Event) : Event.exposed c p s e = Event.exposed c q t e := by
    cases e with
    | wrapper i => simp only [Event.exposed,wrapperEvent,Call.scoreAddress,score]
    | inner e => exact congrArg (fun x => e.exposed x) call
  unfold trace
  rw [child_trace b handle header,call,site,funext same]

end Libp2p.OnAppScore.RISCV64
