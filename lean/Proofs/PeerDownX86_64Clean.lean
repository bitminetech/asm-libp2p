import Proofs.PeerDownApart
import Proofs.PeerDownX86_64Unlink
namespace Libp2p.PeerDown.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable)
open MeshRemove.X86_64 (thenWrite widen unchanged)
variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Mem} {x y : Word}
set_option maxRecDepth 18000
set_option maxHeartbeats 500000
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 900000


theorem cleanOwned (b : Word) (h : c.a.cleaned b) : c.owned b :=
  .inr (Args.cleanChange _ h)

theorem cleanSlots (e : Boundary rights c s) (h : Stable c.a.cleaned t.mem u.mem)
    (slots : Slots c s t.mem) : Slots c s u.mem := by
  have keep (x : Word) (w : c.localWord x) : peek u.mem x = peek t.mem x := by
    apply MeshRemove.X86_64.kept (x:=x) h
    rintro b ⟨j,hj⟩
    exact fun h => (e.stackApart _ (e.slot _ w b ⟨j.val,j.isLt,hj⟩)).1 (Args.cleanState e.geometry _ h)
  have savedRet : peek u.mem c.stack = peek t.mem c.stack := by
    apply MeshRemove.X86_64.kept (x:=c.stack) h
    rintro b ⟨j,hj⟩ hb
    exact e.returnApart b (cleanOwned _ hb) ⟨j.val,j.isLt,hj⟩
  exact ⟨(keep (c.frame+48) (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))).trans slots.state,
    (keep (c.frame+56) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))).trans slots.request,
    (keep (c.frame+64) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))).trans slots.actions,
    (keep (c.frame+72) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))).trans slots.peer,
    savedRet.trans slots.link⟩


theorem unlinkFrame (_e : Boundary rights c s)
    (mem : u.mem = (poke (poke (poke t.mem (c.a.peer+8) (BitVec.allOnes 64)) (c.a.peer+80) (BitVec.allOnes 64)) (c.a.peer+88) (BitVec.allOnes 64))) :
    Stable c.a.unlinked t.mem u.mem := by
  have d0 := unchanged t.mem c.a.unlinked
  have d1 := d0.word (p:=c.a.peer+8) (v:=BitVec.allOnes 64) (fun b hit =>
    Or.inl hit)
  have d2 := d1.word (p:=c.a.peer+80) (v:=BitVec.allOnes 64) (fun b hit =>
    (fun h => Or.inr (Or.inl h)) hit)
  have d3 := d2.word (p:=c.a.peer+88) (v:=BitVec.allOnes 64) (fun b hit =>
    (fun h => Or.inr (Or.inr h)) hit)
  exact mem.symm ▸ d3

theorem keepOriginal (e : Boundary rights c s) (h : Stable c.a.unlinked t.mem u.mem)
    (old : Original c.a (peek t.mem)) : Original c.a (peek u.mem) := by
  apply old.unlink e.geometry
  intro x hx away
  apply MeshRemove.X86_64.kept (x:=x) h
  rintro b ⟨j,hj⟩
  exact away b ⟨j.val,j.isLt,hj⟩

end Libp2p.PeerDown.X86_64
