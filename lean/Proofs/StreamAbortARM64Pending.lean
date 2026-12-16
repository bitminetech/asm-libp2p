import Proofs.StreamAbortARM64Hidden
import Proofs.StreamAbortARM64Full
import Proofs.StreamAbortARM64Reset
import Proofs.StreamAbortARM64Other
import Proofs.StreamAbortARM64Remote
import Proofs.StreamAbortARM64Protocol
import Proofs.StreamAbortARM64Short
import Proofs.StreamAbortARM64Failed
import Proofs.StreamAbortARM64Check
namespace Libp2p.StreamAbort.ARM64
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
  by_cases app : q.kind = 3
  · by_cases quiet : flags q &&& 128 = 0
    · exact pathHidden e app quiet
    by_cases small : room q < 24
    · exact pathFull e app quiet small
    exact pathReset e app quiet small
  by_cases zero : q.kind = 0
  · by_cases remote : flags q &&& 1 = 0
    · exact pathRemote e zero remote
    by_cases target : q.target = 3
    · by_cases small : room q < 32
      · exact pathShort e zero remote target small
      exact pathFailed e zero remote target small
    exact pathProtocol e zero remote target
  exact pathOther e app zero

theorem changes (e : CallBoundary b s q) : Stable (owned s q) s.mem (pending s q) := by
  unfold pending emit delivery
  cases notice q with
  | silent => exact stored s q
  | reset =>
    by_cases fit : room q < 24 <;> simp only [fit,↓reduceIte]
    · exact stored s q
    · have h := fit
      obtain ⟨_,_,_,_,_,_,_,_,st⟩ := resetWrites e h
      exact st
  | failed =>
    by_cases fit : room q < 32 <;> simp only [fit,↓reduceIte]
    · exact stored s q
    · have h := fit
      obtain ⟨_,_,_,_,_,_,_,_,_,_,st⟩ := failedWrites e h
      exact st

theorem withinList (s : State) {a : Word} {k : Nat} (h : k + 8 ≤ q.failure.extent)
    (ha : Contains (actions s + word k) 8 a) : Contains (actions s) q.failure.extent a :=
  subrange k h ha

theorem cursorWithin (e : CallBoundary b s q) {a : Word} {k : Nat} (h : ¬room q < word (k+8)) (small : k ≤ 24)
    (ha : Contains (actions s + cursor q + word k) 8 a) : Contains (actions s) q.failure.extent a := by
  have inside : q.failure.offset + q.failure.count ≤ q.failure.extent := e.valid.actions.within
  rw [BitVec.lt_def,roomValue e.valid,word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)] at h
  apply withinList s (k:=q.failure.offset + q.failure.count + k) (by omega)
  simpa only [cursor,offset,count,word,BitVec.ofNat_add,BitVec.add_assoc] using ha

theorem listOnly (e : CallBoundary b s q) :
    Stable (Contains (actions s) q.failure.extent) (pair s) (pending s q) := by
  have bound : 24 ≤ q.failure.extent := by
    have lo : 24 ≤ q.failure.offset := e.valid.actions.header
    have hi : q.failure.offset + q.failure.count ≤ q.failure.extent := e.valid.actions.within
    omega
  have recd {m : Memory} (st : Stable (Contains (actions s) q.failure.extent) (pair s) m)
      (fit : ¬room q < 24) (x y z : Word) :
      Stable (Contains (actions s) q.failure.extent) (pair s)
        (record Memory.write64 (actions s) q x y z m) := by
    have a := st.word (p:=actions s+16) (v:=count q+x) (fun _ h => withinList s (q:=q) (k:=16) bound h)
    have d := a.word (p:=actions s+cursor q) (v:=x)
      (fun _ h => cursorWithin (k:=0) e (by bv_omega) (by decide) (by simpa [word] using h))
    have f := d.word (p:=actions s+cursor q+8) (v:=y)
      (fun _ h => cursorWithin (k:=8) e (by bv_omega) (by decide) h)
    exact f.word (fun _ h => cursorWithin (k:=16) e fit (by decide) h)
  unfold pending emit delivery
  cases notice q with
  | silent => exact Stable.refl _ _
  | reset =>
    by_cases fit : room q < 24 <;> simp only [fit,↓reduceIte]
    · exact Stable.refl _ _
    · exact recd (Stable.refl _ _) fit _ _ _
  | failed =>
    by_cases fit : room q < 32 <;> simp only [fit,↓reduceIte]
    · exact Stable.refl _ _
    · exact recd ((Stable.refl _ _).word (fun _ h => cursorWithin (k:=24) e fit (by decide) h))
        (by bv_omega) _ _ _

theorem readable (u : State) (q : Request) {a : Word} {k : Nat} (start : u.mem.canRead a k = true) :
    (StreamReset.ARM64.result u q.reset).canRead a k = true := by
  have applyAll (m : Memory) (xs : List HeapFree.Edit) (h : m.canRead a k = true) :
      (HeapFree.applyEdits Memory.write64 (ptr u) m xs).canRead a k = true := by
    induction xs generalizing m with
    | nil => exact h
    | cons x xs ih => exact ih _ (PeerEvict.ARM64.writeWordReadable _ _ _ h)
  have loop (m : Memory) (xs : List StreamReset.Node) (h : m.canRead a k = true) :
      (StreamReset.reference Memory.write64 (StreamReset.ARM64.marshal u) (ptr u) q.reset xs m).canRead a k = true := by
    induction xs generalizing m with
    | nil =>
      rw [StreamReset.reference,StreamReset.finishState]
      repeat apply PeerEvict.ARM64.writeWordReadable
      exact h
    | cons x xs ih =>
      rw [StreamReset.reference]
      apply ih
      unfold StreamReset.release HeapFree.expected StreamReset.ARM64.marshal
      apply applyAll
      repeat apply PeerEvict.ARM64.writeWordReadable
      exact h
  exact loop _ _ ((StreamReset.ARM64.spilled u q.reset).2.1 _ _ start)

theorem calleeStable (out : t.mem = StreamReset.ARM64.result u q.reset) (foot : StreamReset.ARM64.Footprint u t q.reset) :
    Stable (StreamReset.ARM64.owned u q.reset) u.mem t.mem := by
  have perms (perm : Option Perm → Bool) (p : Word) (n : Nat) :
      t.mem.allPerm perm p n = u.mem.allPerm perm p n := by
    induction n generalizing p with
    | zero => rfl
    | succ n ih => simp only [Memory.allPerm,foot.1,ih]
  exact ⟨foot.1,fun a k h => by rw [out]; exact readable _ _ h,
    fun a k => by simp only [Memory.canWrite,perms],foot.2⟩

theorem guardFrame (e : CallBoundary b s q) (sp : u.sp = frame s) (p : ptr u = ptr s)
    (mem : u.mem = pending s q) (out : t.mem = StreamReset.ARM64.result u q.reset) (foot : StreamReset.ARM64.Footprint u t q.reset) :
    Stable (owned s q) s.mem t.mem ∧ t.mem.read64 (frame s) = s.readReg64 .x29 ∧
      t.mem.read64 (frame s+8) = s.readReg64 .lr := by
  have delta := calleeStable (q:=q) out foot
  have full : Stable (owned s q) s.mem u.mem := by rw [mem]; exact changes e
  have sub : ∀ a, StreamReset.ARM64.owned u q.reset a → owned s q a := by
    intro a ha
    change Contains (u.sp-48) 48 a ∨ Contains (ptr u) q.reset.heap.extent a at ha
    rw [sp,p] at ha
    exact .inr (.inr (Or.symm ha))
  have keep (k : Nat) (fit : k+8 ≤ 16) :
      t.mem.read64 (frame s+word k) = (pair s).read64 (frame s+word k) := by
    have localMem (j : Nat) (hj : j < 8) :
        localBytes s (PeerEvict.ARM64.address (frame s+word k) j) :=
      frameWord s k fit ⟨⟨j,hj⟩,rfl⟩
    have protectedSlot : ∀ j < 8, ¬StreamReset.ARM64.owned u q.reset
        (PeerEvict.ARM64.address (frame s+word k) j) := by
      intro j hj bad
      change Contains (u.sp-48) 48 _ ∨ Contains (ptr u) q.reset.heap.extent _ at bad
      rw [sp,p] at bad
      rcases bad with ⟨l,eq⟩|h
      · unfold PeerEvict.ARM64.address word at eq; bv_omega
      exact (e.stackApart _ (.inl (localMem j hj))).1 h
    rw [delta.read64 protectedSlot,mem]
    exact (listOnly e).read64 (fun j hj => (e.stackApart _ (.inl (localMem j hj))).2)
  have fp := keep 0 (by decide)
  simp [word] at fp
  have early := StreamReset.ARM64.earlier (s.mem.write64 (frame s) (s.readReg64 .x29))
    (frame s) (s.readReg64 .lr) 0 8 (by decide) (by decide)
  simp [StreamReset.ARM64.address] at early
  exact ⟨StreamReset.ARM64.thenWrite full (StreamReset.ARM64.widen delta sub),
    fp.trans (early.trans (readWordWrite _ _ _)),(keep 8 (by decide)).trans (readWordWrite _ _ _)⟩

end Libp2p.StreamAbort.ARM64
