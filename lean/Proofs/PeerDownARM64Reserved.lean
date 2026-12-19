import Proofs.PeerDownRecord
import Proofs.ActionReserveARM64Equal
import Proofs.PeerDownARM64Work
namespace Libp2p.PeerDown.ARM64
open Arm64
open PeerRelease.ARM64 (Access Observation Contains)
open VarintLength.ARM64 (ambient)
open PeerEvict.ARM64 (Stable)
open MeshRemove.ARM64 (thenWrite widen unchanged)
variable {c : Call} {s t u : State} {m n : Memory} {x y : Word}
set_option maxRecDepth 18000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 450000



theorem reservedFrame (e : Boundary c s)
    (mem : u.mem = reserved c t) :
    Stable c.a.actionBytes t.mem u.mem ∧
    (ShellEvent.Fits c.a.q.action → peek u.mem (c.a.actions+16) =
      word (ShellEvent.newCount c.a.q.action)) := by
  rw [mem]
  constructor
  · apply ShellEvent.append_invariant (P:=Stable c.a.actionBytes t.mem) (unchanged _ _)
    intro m x v d room loc
    exact d.word (p:=x) (v:=v) (fun y hit =>
      targetWithin e.geometry.action room loc y ⟨hit.choose.val,hit.choose.isLt,hit.choose_spec⟩)
  · intro room
    apply appendCount (put:=poke) (read:=peek) t.mem e.geometry room
    · exact fun n v => PeerEvict.ARM64.readWordWrite n (c.a.actions+16) v
    · intro n x v loc sep
      apply MeshRemove.ARM64.freshWord (x:=c.a.actions+16) (y:=x) (m:=n) v
      rintro a ⟨j,hj⟩ ⟨k,hk⟩
      exact sep a ⟨j.val,j.isLt,hj⟩ ⟨k.val,k.isLt,hk⟩

theorem actionSlots (e : Boundary c s) (h : Stable c.a.actionBytes t.mem u.mem)
    (slots : Slots c s t.mem) : Slots c s u.mem := by
  have keep (x : Word) (w : c.localWord x) : peek u.mem x = peek t.mem x := by
    apply MeshRemove.ARM64.kept (x:=x) h
    rintro b ⟨j,hj⟩
    exact (e.stackApart _ (e.slot _ w b ⟨j.val,j.isLt,hj⟩)).2.2
  exact ⟨(keep (c.frame) (.inl rfl)).trans slots.fp,
    (keep (c.frame+8) (.inr (.inl rfl))).trans slots.link,
    (keep (c.frame+16) (.inr (.inr (.inl rfl)))).trans slots.state,
    (keep (c.frame+24) (.inr (.inr (.inr (.inl rfl))))).trans slots.request,
    (keep (c.frame+32) (.inr (.inr (.inr (.inr (.inl rfl)))))).trans slots.actions,
    (keep (c.frame+40) (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))).trans slots.peer⟩

end Libp2p.PeerDown.ARM64
