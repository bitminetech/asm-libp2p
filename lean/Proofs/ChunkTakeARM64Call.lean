import Proofs.ChunkTakeARM64Setup

namespace Libp2p.ChunkTake.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 10000000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}


theorem boundary (e : CallBoundary b s q) (a : Args b s t q) :
    HeapFree.ARM64.CallBoundary (b-41552) t q.heap := by
  have st : Stable (owned s q) s.mem t.mem := a.memory.symm ▸ widen (savedOk s q) (within e)
  have base := e.codeStart
  have upper := e.codeExtent
  have im := loaded e st ⟨41,by decide⟩
  change (b+164).toNat % 4 = 0 ∧ t.mem.canExec (b+164) 4 = true ∧ _ at im
  refine ⟨HeapFree.ARM64.image_transport e.callee (fun j => st.2.2.2 _ fun h =>
    (e.separate _ h).2.1 ⟨j,rfl⟩),by bv_omega,a.pc,a.live,e.valid.heap,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · change HeapFree.Inputs t.mem.read64 (ptr t) (arg t) q.heap
    rw [a.memory,a.state,a.request]
    exact heapInput e
  · change t.mem.canRead (arg t) 8 = true
    rw [a.request]
    exact st.2.1 _ _ e.request
  · intro i hi
    have pt : HeapFree.ARM64.ptr t = ptr s := a.state
    rw [pt]
    exact ⟨st.2.1 _ _ (e.rights _ hi).1,(st.2.2.1 _ _).trans (e.rights _ hi).2⟩
  · exact (show (arg t).toNat + 8 ≤ 2^64 by rw [a.request]; have := e.requestSpan; omega)
  · exact (show (arg t).toNat % 8 = 0 by rw [a.request]; exact e.requestAlignment)
  · exact (show (ptr t).toNat + q.heap.extent ≤ 2^64 by rw [a.state]; exact e.stateSpan)
  · exact (show (ptr t).toNat % 8 = 0 by rw [a.state]; exact e.stateAlignment)
  · rw [a.stack]; exact (alignment e).1
  · rintro x ⟨i,si,h⟩
    change Contains (ptr t+word i) 8 x at h
    rw [a.state] at h
    have h' := stateWord si h
    have g := e.separate _ (.inr (.inl h'))
    change _ ∧ ¬Contains (arg t) 8 x ∧ _
    rw [a.request,a.link]
    exact ⟨g.2.1,g.2.2.1,
      fun v => g.1 (subrange 164 (by decide) v)⟩
  · intro i
    rw [a.link]
    have h : (HeapFree.word (4*i.val)).toNat < 228 := by
      rw [HeapFree.exactWord (by omega)]; omega
    bv_omega
  · rw [a.link]; exact im.2.1
  · rw [a.link]; exact im.1

theorem finishHeap (reject : complete q) (a : Args b s t q) (h : HeapFree.ARM64.Preserved t u)
    (zero : HeapFree.ARM64.ptr u = 0) (mem : u.mem = HeapFree.ARM64.result t q.heap) :
    Done b s u q := by
  refine ⟨⟨(congrArg State.status h.2.1).trans a.live,(congrArg State.sp h.2.1).trans a.stack,
    h.2.1.trans a.other,?_⟩,h.1.trans a.link,?_,zero⟩
  · exact fun i hi x y z => (h.2.2 _ hi).trans (a.regs i hi x y z)
  · rw [result,reference,if_pos reject]
    change u.mem = HeapFree.expected Memory.write64 (ptr s) q.heap (saved s q)
    rw [←a.memory,←a.state]
    exact mem

def changes (s : State) (q : Request) (a : Word) :=
  stateBytes s q a ∨ Contains (arg s+8) 8 a ∨ transport s q a

theorem updatedChanges (e : CallBoundary b s q) :
    Stable (changes s q) (spills s) (updated s q) := by
  unfold updated advance
  apply Stable.word
  · apply Stable.word
    · apply Stable.word
      · apply copyStable (Stable.refl _ _)
        exact fun i hi => .inr (.inr ⟨⟨i,hi⟩,rfl⟩)
      · exact fun _ h => .inr (.inl h)
    · exact fun _ h => .inl (cellBytes (chunkCell e.valid _ 16 (by decide) (by decide)) h)
  · exact fun _ h => .inl (cellBytes (streamCell e.valid _ 104 (by decide) (by decide)) h)

theorem savedChanges (e : CallBoundary b s q) :
    Stable (changes s q) (spills s) (saved s q) := by
  unfold saved detach
  have st := (updatedChanges e).word (p:=stream (ptr s) q+88) (v:=q.next)
    (fun _ h => .inl (cellBytes (streamCell e.valid _ 88 (by decide) (by decide)) h))
  split
  · exact st.word (fun _ h => .inl (cellBytes (streamCell e.valid _ 96 (by decide) (by decide)) h))
  · exact st

theorem finalChanges (e : CallBoundary b s q) :
    Stable (changes s q) (spills s) (result s q) := by
  unfold result reference
  split
  · have applyAll (m : Memory) (xs : List HeapFree.Edit)
        (ok : ∀ x ∈ xs, HeapFree.Slot q.heap x.1) :
        Stable (stateBytes s q) m (HeapFree.applyEdits Memory.write64 (ptr s) m xs) := by
      induction xs generalizing m with
      | nil => exact Stable.refl _ _
      | cons x xs ih =>
        exact thenWrite ((Stable.refl _ m).word (fun _ h => stateWord (ok _ List.mem_cons_self) h))
          (ih _ (fun _ h => ok _ (List.mem_cons_of_mem _ h)))
    apply thenWrite (savedChanges e)
    exact widen (applyAll _ _ (HeapFree.outcome e.valid.heap).2.2) (fun _ h => .inl h)

  · exact updatedChanges e

end Libp2p.ChunkTake.ARM64
