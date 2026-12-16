import Requirements.ConnNewARM64Equal
import Proofs.ConnNewARM64Verify
namespace Libp2p.ConnNew.ARM64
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
theorem heapUnique {v : State} (a : HeapRun b s q v t) (d : HeapRun b s q v u) : t = u := by
  unfold HeapRun at a d
  split at a
  next h =>
    rw [if_pos h] at d
    obtain ⟨_,_,p,_,_,x,l⟩ := a
    obtain ⟨_,_,p',_,_,x',l'⟩ := d
    cases segment_unique p p' rfl
    cases HeapAlloc.ARM64.segment_unique x x' rfl
    exact segment_unique l l' rfl
  next h => rw [if_neg h] at d; exact a.symm.trans d


theorem sameStep {ev : AllocSlot.ARM64.Observation}
    (h : AllocSlot.ARM64.ObservedStep b s ev t)
    (g : AllocSlot.ARM64.ObservedStep b s ev u) : t = u := by
  cases h with
  | retire i _ fetch _ =>
    generalize he : (s.pc,AllocSlot.ARM64.accesses s AllocSlot.ARM64.instructions[i.val]) = x at g
    cases g with
    | retire j _ fetch' _ =>
      rw [Option.some.inj (fetch.symm.trans fetch')]

theorem slotUnique {ev : List AllocSlot.ARM64.Observation}
    (h : AllocSlot.ARM64.ObservedRun b s ev t)
    (g : AllocSlot.ARM64.ObservedRun b s ev u) : t = u := by
  induction h generalizing u with
  | done => cases g; rfl
  | next st _ ih =>
    cases g with
    | next st' r => cases sameStep st st'; exact ih r

theorem unique (a : Run b s t q) (d : Run b s u q) : t = u := by
  obtain ⟨_,_,_,_,_,x,y,z,v,r⟩ := a
  obtain ⟨_,_,_,_,_,x',y',z',v',r'⟩ := d
  cases slotUnique x x'
  cases segment_unique y y' rfl
  cases heapUnique z z'
  have h := show ∀ {i j k : State},
      (if offset q = 0 then i = j else Part b s q publishPath i j) →
      (if offset q = 0 then i = k else Part b s q publishPath i k) → j = k from by
    intro i j k l m
    split at l
    next eq => rw [if_pos eq] at m; exact l.symm.trans m
    next eq => rw [if_neg eq] at m; exact segment_unique l m rfl
  cases h v v'
  exact segment_unique r r' rfl

theorem bound (e : CallBoundary b s q) : cost b s q ≤ 3925 + 11*q.table.heads.length := by
  have a : (lookupTrace b s q).length ≤ 11*q.table.heads.length + 1270 :=
    (AllocSlot.ARM64.equal.termination _ _ _ e.slotEntry).choose_spec.2.1
  have h : (heapTrace b s q).length ≤ 2600 := HeapAlloc.ARM64.bound e.valid.heap
  have st : (stages q).length ≤ 55 := by
    simp only [stages,List.length_append,selectPath,receivePath]
    repeat
      first | decide | split
  unfold cost
  split <;> omega

end Libp2p.ConnNew.ARM64
