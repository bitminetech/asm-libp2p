import Proofs.StreamRemoteFinARM64Equal
import Proofs.MuxEndFrameARM64Dead
import Proofs.MuxEndFrameARM64Plain
import Proofs.MuxEndFrameARM64Fin
import Proofs.MuxEndFrameARM64Reset
import Proofs.StreamKillARM64Equal
namespace Libp2p.MuxEndFrame.ARM64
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
  by_cases live : q.live = 0#64
  · exact pathDead e live
  by_cases rst : q.flags &&& 8#64 = 0#64
  · by_cases fin : q.flags &&& 4#64 = 0#64
    · exact pathPlain e live rst fin
    exact pathFin e live rst fin
  exact pathReset e live rst

theorem stateWrites (e : CallBoundary b s q) :
    Stable (Contains (ptr s) q.extent) (pair s) (pending s q) := by
  unfold pending detach
  refine (Stable.refl _ _).word ?_
  intro a ha
  apply subrange (n:=8) (q.connection+1464) (by have := e.valid.bound; omega : _ + 8 ≤ q.extent)
  simpa [conn,word,BitVec.ofNat_add,BitVec.add_assoc] using ha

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
    exact .inr (.inr ⟨⟨j.val,Nat.lt_of_lt_of_le j.isLt (Nat.le_of_eq (e.valid.active hit.1).2.2.2)⟩,eq⟩)
  · left
    apply subrange 0 (by decide : 0+80 ≤ 96)
    simpa [BitVec.sub_eq_add_neg,BitVec.add_assoc] using x

theorem calleeStable (call : StreamKill.ARM64.CallBoundary (b-3984) u q.kill) (out : t.mem = StreamKill.ARM64.result (b-3984) u q.kill) (foot : StreamKill.ARM64.Footprint u t q.kill) :
    Stable (StreamKill.ARM64.owned u q.kill) u.mem t.mem := by
  have perms (perm : Option Perm → Bool) (p : Word) (n : Nat) :
      t.mem.allPerm perm p n = u.mem.allPerm perm p n := by
    induction n generalizing p with
    | zero => rfl
    | succ n ih => simp only [Memory.allPerm,foot.1,ih]
  exact ⟨foot.1,fun a k h => by rw [out]; exact StreamKill.ARM64.readable (b-3984) _ q.kill ((StreamKill.ARM64.changes call).2.1 _ _ h),
    fun a k => by simp only [Memory.canWrite,perms],foot.2⟩

theorem guardFrame (e : CallBoundary b s q) (hit : matched q)
    (call : StreamKill.ARM64.CallBoundary (b-3984) u q.kill) (d : actions u = actions s) (sp : u.sp = frame s) (p : ptr u = ptr s)
    (mem : u.mem = pending s q) (out : t.mem = StreamKill.ARM64.result (b-3984) u q.kill) (foot : StreamKill.ARM64.Footprint u t q.kill) :
    Stable (owned s q) s.mem t.mem ∧ t.mem.read64 (frame s) = s.readReg64 .x29 ∧
      t.mem.read64 (frame s+8) = s.readReg64 .lr := by
  have delta := calleeStable (b:=b) (q:=q) call out foot
  have full : Stable (owned s q) s.mem u.mem := by rw [mem]; exact changes e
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

theorem finArea (e : CallBoundary b s q) (h : finish q) (p : ptr u = slot (ptr s) q)
    (d : arg u = actions s) {a : Word} (inside : StreamRemoteFin.ARM64.owned u q.fin a) :
    Contains (actions s) q.kill.failure.extent a ∨ Contains (ptr s) q.extent a := by
  change Contains (ptr u+24) 8 a ∨ Contains (arg u+16) 8 a ∨
    (StreamRemoteFin.fits q.fin ∧ (Contains (StreamRemoteFin.dest (arg u) q.fin) 8 a ∨
      Contains (StreamRemoteFin.dest (arg u) q.fin+8) 8 a ∨ Contains (StreamRemoteFin.dest (arg u) q.fin+16) 8 a)) at inside
  rw [p,d] at inside
  have row := e.valid.row h.1
  have header : 24 ≤ q.fin.offset := (e.valid.actions h).header
  have pos : q.fin.offset + q.fin.count ≤ q.fin.extent := (e.valid.actions h).within
  change Contains (actions s) q.fin.extent a ∨ _
  rcases inside with z|z|⟨fit,z⟩
  · right
    apply subrange (n:=8) (q.kill.reset.slot + 24) (by omega : _ + 8 ≤ q.extent)
    simpa [slot,StreamKill.slot,StreamKill.word,word,BitVec.ofNat_add,BitVec.add_assoc] using z
  · left
    exact subrange 16 (by omega) z
  left
  have enough := (StreamRemoteFin.outcome q.fin).2.2.2.2 fit |>.2
  rcases z with z|z|z
  · apply subrange (n:=8) (StreamRemoteFin.cursor q.fin + 0) (by omega : _ + 8 ≤ q.fin.extent)
    simpa [StreamRemoteFin.dest,StreamRemoteFin.word,word,BitVec.ofNat_add,BitVec.add_assoc] using z
  · apply subrange (n:=8) (StreamRemoteFin.cursor q.fin + 8) (by omega : _ + 8 ≤ q.fin.extent)
    simpa [StreamRemoteFin.dest,StreamRemoteFin.word,word,BitVec.ofNat_add,BitVec.add_assoc] using z
  · apply subrange (n:=8) (StreamRemoteFin.cursor q.fin + 16) (by omega : _ + 8 ≤ q.fin.extent)
    simpa [StreamRemoteFin.dest,StreamRemoteFin.word,word,BitVec.ofNat_add,BitVec.add_assoc] using z

theorem guardFin (e : CallBoundary b s q) (h : finish q) (p : ptr u = slot (ptr s) q)
    (d : arg u = actions s) (mem : u.mem = pending s q) (out : t.mem = StreamRemoteFin.ARM64.result u q.fin) :
    Stable (owned s q) s.mem t.mem ∧ t.mem.read64 (frame s) = s.readReg64 .x29 ∧
      t.mem.read64 (frame s+8) = s.readReg64 .lr := by
  have delta : Stable (StreamRemoteFin.ARM64.owned u q.fin) u.mem t.mem := by
    rw [out]; exact StreamRemoteFin.ARM64.stableResult _ _
  have full : Stable (owned s q) s.mem u.mem := by rw [mem]; exact changes e
  have sub : ∀ a, StreamRemoteFin.ARM64.owned u q.fin a → owned s q a := by
    intro a ha
    rcases finArea e h p d ha with z|z
    · exact .inr (.inl z)
    · exact .inr (.inr (.inl z))
  have keep (k : Nat) (fit : k+8 ≤ 16) :
      t.mem.read64 (frame s+word k) = (pair s).read64 (frame s+word k) := by
    have localMem (j : Nat) (hj : j < 8) :
        localBytes s (PeerEvict.ARM64.address (frame s+word k) j) :=
      frameWord s k fit ⟨⟨j,hj⟩,rfl⟩
    have protectedSlot : ∀ j < 8, ¬StreamRemoteFin.ARM64.owned u q.fin
        (PeerEvict.ARM64.address (frame s+word k) j) := by
      intro j hj bad
      rcases finArea e h p d bad with h|h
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


end Libp2p.MuxEndFrame.ARM64
