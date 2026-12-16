import Proofs.OnStreamWriteARM64Select
namespace Libp2p.OnStreamWrite.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 2600000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}

open StreamReset.ARM64 (widen thenWrite Kept)
attribute [local instance] AppStream.ARM64.fixedPlacement AppStream.ARM64.fixedStream

theorem queueEffect (v : StreamQueue.Valid q.queue) (b : Word) (s : State) :
    Stable (StreamQueue.ARM64.owned s q.queue) s.mem (StreamQueue.ARM64.result b s q.queue) := by
  have copied {n : Memory} {a : Word} (h : Stable (StreamQueue.ARM64.owned s q.queue) s.mem n)
      (xs : List StreamQueue.Byte)
      (d : ∀ i < xs.length, StreamQueue.ARM64.owned s q.queue (a+word i)) :
      Stable (StreamQueue.ARM64.owned s q.queue) s.mem (StreamQueue.emit Memory.write8 a n xs) := by
    induction xs generalizing a n with
    | nil => exact h
    | cons x xs ih =>
      rw [StreamQueue.emit]
      refine ih (StreamQueue.ARM64.byteStable h ?_ _) ?_
      · simpa [word] using d 0 (by simp)
      · intro i hi
        have w := d (1 + i) (by simp; omega)
        rw [word,BitVec.ofNat_add,← BitVec.add_assoc] at w
        exact w
  unfold StreamQueue.ARM64.result
  split
  · exact StreamQueue.ARM64.widenLocal (StreamQueue.ARM64.savedStable s)
  next nz =>
    rw [StreamQueue.reference,if_neg nz]
    split
    · exact StreamQueue.ARM64.widenBefore (StreamQueue.ARM64.allocStable v b s)
    next pos =>
      exact copied (StreamQueue.ARM64.linkedStable v pos b s) q.queue.bytes
        (fun i hi => .inr (.inr ⟨pos,.inr (.inr (.inr ⟨i,hi,rfl⟩))⟩))

theorem abortEffect (e : StreamAbort.ARM64.CallBoundary b s q.abort)
    (out : t.mem = StreamAbort.ARM64.result b s q.abort) (foot : StreamAbort.ARM64.Footprint s t q.abort) :
    Stable (StreamAbort.ARM64.owned s q.abort) s.mem t.mem := by
  have perms (perm : Option Perm → Bool) (p : Word) (n : Nat) :
      t.mem.allPerm perm p n = s.mem.allPerm perm p n := by
    induction n generalizing p with
    | zero => rfl
    | succ n ih => simp only [Memory.allPerm,foot.1,ih]
  refine ⟨foot.1,?_,fun a k => by simp only [Memory.canWrite,perms],foot.2⟩
  intro a k h
  rw [out]
  exact StreamAbort.ARM64.readable (StreamAbort.ARM64.nested b s q.abort) q.abort
    ((StreamAbort.ARM64.changes e).2.1 _ _ h)

theorem belowFrame {a : Word} (s : State) (i : Nat) (h : i ≤ 96)
    (ha : Contains (frame s-word i) i a) : Contains (frame s-96) 96 a := by
  have eq : frame s-word i = frame s-96+word (96 - i) := by unfold word; bv_omega
  rw [eq] at ha
  exact subrange (96 - i) (by omega) ha

theorem preparedStable (b : Word) (s : State) (q : Request) :
    Stable (SafeStack s) (saved s) (prepared s q (marked b s q)) :=
  ((markedStable b s q).word (fun _ h => .inr (innerWord s 0 (by decide) h))).word
    (fun _ h => .inr (innerWord s 8 (by decide) h))

theorem enqueueEffect (e : CallBoundary b s q) (a : Active q) (f : Fits q)
    (args : ChildArgs s u (prepared s q (marked b s q)) (b+64496) (b+108) (frame s+40) (arg s+32))
    (out : t.mem = StreamQueue.ARM64.result (b+64496) u q.queue) :
    Stable (Rest s q) (saved s) t.mem ∧ t.mem = enqueue b s q (marked b s q) := by
  obtain ⟨_,_,p,x,y,sp,fp,lr,mem⟩ := args
  rw [out]
  constructor
  · have start : Stable (Rest s q) (saved s) u.mem := by rw [mem]; exact restStack (preparedStable b s q) q
    refine thenWrite start (widen (queueEffect (q:=q) (e.valid.queue a f) _ _) ?_)
    intro k hk
    change Contains (u.sp-48) 48 k ∨ StreamQueue.Writes (ptr u) (arg u) q.queue k at hk
    rw [sp,p,x] at hk
    rcases hk with h|h
    · exact .inl (belowFrame s 48 (by decide) h)
    rcases e.queueWrites a f _ h with h|h
    · exact .inr (.inr (.inl h))
    exact .inr (.inl (innerWord s 0 (by decide) h))
  · unfold enqueue StreamQueue.ARM64.result StreamQueue.ARM64.spill StreamQueue.ARM64.saved
      StreamQueue.ARM64.pair StreamQueue.ARM64.frame
    change StreamQueue.ARM64.ptr u = ptr s at p
    change StreamQueue.ARM64.arg u = frame s+40 at x
    change StreamQueue.ARM64.src u = arg s+32 at y
    rw [p,x,y,sp,fp,lr,mem]
    rfl

theorem abortChanges (e : CallBoundary b s q) (r : Reject q)
    (h : Stable (Rest s q) (saved s) (beforeAbort b s q))
    (args : ChildArgs s u ((beforeAbort b s q).write64 (frame s+72) 4)
      (b-2208) (b+136) (frame s+56) (actions s))
    (out : t.mem = StreamAbort.ARM64.result (b-2208) u q.abort)
    (foot : StreamAbort.ARM64.Footprint u t q.abort) :
    Stable (Rest s q) (saved s) t.mem ∧ t.mem = abort b s q (beforeAbort b s q) := by
  have delta := abortEffect (q:=q) (e.abortEntry r u args) out foot
  obtain ⟨_,_,p,_,y,sp,fp,lr,mem⟩ := args
  constructor
  · have start : Stable (Rest s q) (saved s) u.mem := by
      rw [mem]
      exact h.word (fun _ w => .inr (.inl (innerWord s 32 (by decide) w)))
    refine thenWrite start (widen delta ?_)
    intro k hk
    change Contains (u.sp-16) 16 k ∨ Contains (actions u) q.abort.failure.extent k ∨
      Contains (ptr u) q.abort.reset.heap.extent k ∨ Contains (u.sp-16-48) 48 k at hk
    rw [sp,p,y,e.valid.resetExtent r] at hk
    rcases hk with g|g|g|g
    · exact .inl (belowFrame s 16 (by decide) g)
    · exact .inr (.inr (.inr g))
    · exact .inr (.inr (.inl g))
    · have eq : frame s-16-48 = frame s-96+word 32 := by unfold word; bv_omega
      rw [eq] at g
      exact .inl (subrange 32 (by decide) g)
  · rw [out]
    unfold abort StreamAbort.ARM64.result StreamReset.ARM64.result StreamReset.ARM64.spills
      StreamReset.ARM64.initialFrame StreamReset.ARM64.marshal StreamReset.ARM64.frame
    have pointer : StreamReset.ARM64.ptr (StreamAbort.ARM64.nested (b-2208) u q.abort) = ptr s := p
    have stack : (StreamAbort.ARM64.nested (b-2208) u q.abort).sp = frame s-16 := by
      change u.sp-16 = _
      rw [sp]
    have base : (StreamAbort.ARM64.nested (b-2208) u q.abort).readReg64 .x29 = frame s-16 := stack
    have m : (StreamAbort.ARM64.nested (b-2208) u q.abort).mem =
        StreamAbort.emit Memory.write64 (actions s) q.abort
          ((((beforeAbort b s q).write64 (frame s+72) 4).write64 (frame s-16) (frame s)).write64
            (frame s-16+8) (b+136)) := by
      change StreamAbort.emit Memory.write64 (actions u) q.abort
        ((u.mem.write64 (u.sp-16) (u.readReg64 .x29)).write64 (u.sp-16+8) (u.readReg64 .lr)) = _
      rw [y,mem,sp,fp,lr]
    rw [pointer,stack,base,m]
    rfl

end Libp2p.OnStreamWrite.ARM64
