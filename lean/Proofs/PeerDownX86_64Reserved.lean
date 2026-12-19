import Proofs.PeerDownRecord
import Proofs.ActionReserveX86_64Equal
import Proofs.PeerDownX86_64Work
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
set_option maxHeartbeats 450000



theorem reservedFrame (e : Boundary rights c s)
    (mem : u.mem = reserved c t) :
    Stable c.a.actionBytes t.mem u.mem ∧
    (ShellEvent.Fits c.a.q.action → peek u.mem (c.a.actions+16) =
      word (ShellEvent.newCount c.a.q.action)) := by
  rw [mem]
  constructor
  · apply ShellEvent.append_invariant (P:=Stable c.a.actionBytes t.mem) (unchanged _ _)
    intro m x v d room loc
    exact d.word (p:=x) (v:=v) (fun y hit =>
      targetWithin e.geometry.action room loc y hit)
  · intro room
    apply appendCount (put:=poke) (read:=peek) t.mem e.geometry room
    · intro n v
      unfold peek poke read write
      exact PeerEvict.X86_64.readStored n (c.a.actions+16) v
    · intro n x v loc sep
      unfold peek poke read write
      apply MeshRemove.X86_64.freshWord (x:=c.a.actions+16) (y:=x) (m:=n) v
      rintro a ⟨j,hj⟩ ⟨k,hk⟩
      exact sep a ⟨j.val,j.isLt,hj⟩ ⟨k.val,k.isLt,hk⟩

theorem actionSlots (e : Boundary rights c s) (h : Stable c.a.actionBytes t.mem u.mem)
    (slots : Slots c s t.mem) : Slots c s u.mem := by
  have keep (x : Word) (w : c.localWord x) : peek u.mem x = peek t.mem x := by
    apply MeshRemove.X86_64.kept (x:=x) h
    rintro b ⟨j,hj⟩
    exact (e.stackApart _ (e.slot _ w b ⟨j.val,j.isLt,hj⟩)).2.2
  have savedRet : peek u.mem c.stack = peek t.mem c.stack := by
    apply MeshRemove.X86_64.kept (x:=c.stack) h
    rintro b ⟨j,hj⟩ hb
    exact e.returnApart b (.inr (.inr (.inl hb))) ⟨j.val,j.isLt,hj⟩
  exact ⟨(keep (c.frame+48) (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))).trans slots.state,
    (keep (c.frame+56) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))).trans slots.request,
    (keep (c.frame+64) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))).trans slots.actions,
    (keep (c.frame+72) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))).trans slots.peer,
    savedRet.trans slots.link⟩

end Libp2p.PeerDown.X86_64
