import Proofs.QuicStreamResetARM64Key
import Proofs.QuicStreamResetARM64Index
import Proofs.QuicStreamResetARM64Dead
import Proofs.QuicStreamResetARM64Stale
import Proofs.QuicStreamResetARM64Full
import Proofs.QuicStreamResetARM64Reset
import Proofs.StreamKillARM64Equal
namespace Libp2p.QuicStreamReset.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 420000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}

theorem check (e : CallBoundary b s q) : Check b s q := by
  by_cases key : q.key < q.count
  · by_cases index : q.index < q.count
    · by_cases live : q.live = 0
      · exact pathDead e key index live
      by_cases id : q.id = q.event.stream
      · by_cases fit : space q < 56
        · exact pathFull e key index live id fit
        exact pathReset e key index live id fit
      exact pathStale e key index live id
    exact pathIndex e key index
  exact pathKey e key

theorem changes (e : CallBoundary b s q) (hit : matched q) : Stable (owned s q) s.mem (pending s q) := by
  unfold pending notify
  split
  · exact stored s q
  · rename_i fit
    exact (eventWrites e hit fit).2.2.2.2.2.2.2.2.2.2


theorem stateWrites (e : CallBoundary b s q) :
    Stable (Contains (ptr s) q.extent) (pair s) (pending s q) := by
  unfold pending notify
  by_cases fit : space q < 56
  · rw [if_pos fit]; exact Stable.refl _ _
  rw [if_neg fit]
  have bound := e.valid.bound
  have enough : (used q).toNat+56 ≤ q.event.header.size.toNat := by
    have h : 24 + (used q).toNat ≤ q.event.header.size.toNat := e.valid.capacity.2.1
    unfold space at fit
    bv_omega
  have st0 := Stable.refl (Contains (ptr s) q.extent) (pair s)
  have st1 := st0.word (p:=(atList (ptr s) q+16)) (v:=(used q+32)) (fun _ h => by
    apply subrange (n:=8) (q.events.toNat + 16) (by omega : _ + 8 ≤ q.extent)
    simpa [dest,atList,word,BitVec.ofNat_add,BitVec.add_assoc] using h)
  have st2 := st1.word (p:=(dest (ptr s) q)) (v:=(32)) (fun _ h => by
    apply subrange (n:=8) (q.events.toNat + (used q).toNat + 24 + 0) (by omega : _ + 8 ≤ q.extent)
    simpa [dest,atList,word,BitVec.ofNat_add,BitVec.add_assoc] using h)
  have st3 := st2.word (p:=(dest (ptr s) q+8)) (v:=(6)) (fun _ h => by
    apply subrange (n:=8) (q.events.toNat + (used q).toNat + 24 + 8) (by omega : _ + 8 ≤ q.extent)
    simpa [dest,atList,word,BitVec.ofNat_add,BitVec.add_assoc] using h)
  have st4 := st3.word (p:=(dest (ptr s) q+16)) (v:=(q.event.stream)) (fun _ h => by
    apply subrange (n:=8) (q.events.toNat + (used q).toNat + 24 + 16) (by omega : _ + 8 ≤ q.extent)
    simpa [dest,atList,word,BitVec.ofNat_add,BitVec.add_assoc] using h)
  have st5 := st4.word (p:=(dest (ptr s) q+24)) (v:=(0)) (fun _ h => by
    apply subrange (n:=8) (q.events.toNat + (used q).toNat + 24 + 24) (by omega : _ + 8 ≤ q.extent)
    simpa [dest,atList,word,BitVec.ofNat_add,BitVec.add_assoc] using h)
  exact st5

theorem childArea (e : CallBoundary b s q) (hit : matched q) {a : Word} (sp : u.sp = frame s)
    (p : ptr u = ptr s) (d : actions u = actions s) (h : StreamKill.ARM64.owned u q.kill a) :
    Contains (frame s-96) 96 a ∨ Contains (actions s) q.kill.failure.extent a ∨ Contains (ptr s) q.extent a := by
  change Contains (u.sp-16) 16 a ∨ Contains (actions u) q.kill.failure.extent a ∨
    Contains (ptr u) q.kill.free.extent a ∨ Contains (u.sp-16-80) 80 a at h
  rw [sp,p,d] at h
  rcases h with x|x|x|x
  · left
    apply subrange 80 (by decide : 80+16 ≤ 96)
    simpa [BitVec.sub_eq_add_neg,BitVec.add_assoc] using x
  · exact .inr (.inl x)
  · obtain ⟨j,eq⟩ := x
    exact .inr (.inr ⟨⟨j.val,Nat.lt_of_lt_of_le j.isLt (Nat.le_trans (e.valid.beforeEvents hit)
      (Nat.le_trans (Nat.le_add_right _ _) e.valid.bound))⟩,eq⟩)
  · left
    apply subrange 0 (by decide : 0+80 ≤ 96)
    simpa [BitVec.sub_eq_add_neg,BitVec.add_assoc] using x

theorem calleeStable (call : StreamKill.ARM64.CallBoundary (b-4480) u q.kill) (out : t.mem = StreamKill.ARM64.result (b-4480) u q.kill) (foot : StreamKill.ARM64.Footprint u t q.kill) :
    Stable (StreamKill.ARM64.owned u q.kill) u.mem t.mem := by
  have perms (perm : Option Perm → Bool) (p : Word) (n : Nat) :
      t.mem.allPerm perm p n = u.mem.allPerm perm p n := by
    induction n generalizing p with
    | zero => rfl
    | succ n ih => simp only [Memory.allPerm,foot.1,ih]
  exact ⟨foot.1,fun a k h => by rw [out]; exact StreamKill.ARM64.readable (b-4480) _ q.kill ((StreamKill.ARM64.changes call).2.1 _ _ h),
    fun a k => by simp only [Memory.canWrite,perms],foot.2⟩

theorem guardFrame (e : CallBoundary b s q) (hit : matched q)
    (call : StreamKill.ARM64.CallBoundary (b-4480) u q.kill) (d : actions u = actions s) (sp : u.sp = frame s) (p : ptr u = ptr s)
    (mem : u.mem = pending s q) (out : t.mem = StreamKill.ARM64.result (b-4480) u q.kill) (foot : StreamKill.ARM64.Footprint u t q.kill) :
    Stable (owned s q) s.mem t.mem ∧ t.mem.read64 (frame s) = s.readReg64 .x29 ∧
      t.mem.read64 (frame s+8) = s.readReg64 .lr := by
  have delta := calleeStable (b:=b) (q:=q) call out foot
  have full : Stable (owned s q) s.mem u.mem := by rw [mem]; exact changes e hit
  have sub : ∀ a, StreamKill.ARM64.owned u q.kill a → owned s q a := by
    intro a ha
    rcases childArea e hit sp p d ha with h|h|h
    · exact .inr (.inr (.inr h))
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
  have keep (k : Nat) (fit : k+8 ≤ 16) :
      t.mem.read64 (frame s+word k) = (pair s).read64 (frame s+word k) := by
    have localMem (j : Nat) (hj : j < 8) :
        localBytes s (PeerEvict.ARM64.address (frame s+word k) j) :=
      frameWord s k fit ⟨⟨j,hj⟩,rfl⟩
    have protectedSlot : ∀ j < 8, ¬StreamKill.ARM64.owned u q.kill
        (PeerEvict.ARM64.address (frame s+word k) j) := by
      intro j hj bad
      rcases childArea e hit sp p d bad with ⟨l,eq⟩|h|h
      · unfold PeerEvict.ARM64.address word at eq; bv_omega
      · exact (e.stackApart _ (.inl (localMem j hj))).2 h
      exact (e.stackApart _ (.inl (localMem j hj))).1 h
    rw [delta.read64 protectedSlot,mem]
    exact (stateWrites e).read64 (fun j hj => (e.stackApart _ (.inl (localMem j hj))).1)
  have fp := keep 0 (by decide)
  simp [word] at fp
  have early := StreamReset.ARM64.earlier (s.mem.write64 (frame s) (s.readReg64 .x29))
    (frame s) (s.readReg64 .lr) 0 8 (by decide) (by decide)
  simp [StreamReset.ARM64.address] at early
  exact ⟨StreamReset.ARM64.thenWrite full (StreamReset.ARM64.widen delta sub),
    fp.trans (early.trans (readWordWrite _ _ _)),(keep 8 (by decide)).trans (readWordWrite _ _ _)⟩

end Libp2p.QuicStreamReset.ARM64
