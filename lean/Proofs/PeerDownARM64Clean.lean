import Proofs.PeerDownApart
import Proofs.PeerDownARM64Unlink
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
set_option maxHeartbeats 900000


theorem cleanOwned (b : Word) (h : c.a.cleaned b) : c.owned b :=
  .inr (Args.cleanChange _ h)

theorem cleanSlots (e : Boundary c s) (h : Stable c.a.cleaned t.mem u.mem)
    (slots : Slots c s t.mem) : Slots c s u.mem := by
  have keep (x : Word) (w : c.localWord x) : peek u.mem x = peek t.mem x := by
    apply MeshRemove.ARM64.kept (x:=x) h
    rintro b ⟨j,hj⟩
    exact fun h => (e.stackApart _ (e.slot _ w b ⟨j.val,j.isLt,hj⟩)).1 (Args.cleanState e.geometry _ h)
  exact ⟨(keep (c.frame) (.inl rfl)).trans slots.fp,
    (keep (c.frame+8) (.inr (.inl rfl))).trans slots.link,
    (keep (c.frame+16) (.inr (.inr (.inl rfl)))).trans slots.state,
    (keep (c.frame+24) (.inr (.inr (.inr (.inl rfl))))).trans slots.request,
    (keep (c.frame+32) (.inr (.inr (.inr (.inr (.inl rfl)))))).trans slots.actions,
    (keep (c.frame+40) (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))).trans slots.peer⟩


theorem unlinkFrame (_e : Boundary c s)
    (mem : u.mem = (poke (poke (poke t.mem (c.a.peer+8) (BitVec.allOnes 64)) (c.a.peer+80) (BitVec.allOnes 64)) (c.a.peer+88) (BitVec.allOnes 64))) :
    Stable c.a.unlinked t.mem u.mem := by
  have d0 := unchanged t.mem c.a.unlinked
  have d1 := d0.word (p:=c.a.peer+8) (v:=BitVec.allOnes 64) (fun b hit =>
    Or.inl ⟨hit.choose.val,hit.choose.isLt,hit.choose_spec⟩)
  have d2 := d1.word (p:=c.a.peer+80) (v:=BitVec.allOnes 64) (fun b hit =>
    (fun h => Or.inr (Or.inl h)) ⟨hit.choose.val,hit.choose.isLt,hit.choose_spec⟩)
  have d3 := d2.word (p:=c.a.peer+88) (v:=BitVec.allOnes 64) (fun b hit =>
    (fun h => Or.inr (Or.inr h)) ⟨hit.choose.val,hit.choose.isLt,hit.choose_spec⟩)
  exact mem.symm ▸ d3

theorem keepOriginal (e : Boundary c s) (h : Stable c.a.unlinked t.mem u.mem)
    (old : Original c.a (peek t.mem)) : Original c.a (peek u.mem) := by
  apply old.unlink e.geometry
  intro x hx away
  apply MeshRemove.ARM64.kept (x:=x) h
  rintro b ⟨j,hj⟩
  exact away b ⟨j.val,j.isLt,hj⟩

end Libp2p.PeerDown.ARM64
