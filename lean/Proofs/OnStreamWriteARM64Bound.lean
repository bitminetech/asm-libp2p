import Requirements.OnStreamWriteARM64Equal
import Proofs.OnStreamWriteARM64Verify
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

theorem queueUnique {v : State} (a : QueueRun b s q v t) (d : QueueRun b s q v u) : t = u := by
  unfold QueueRun at a d
  split at a
  next h =>
    rw [if_pos h] at d
    obtain ⟨_,_,p,_,_,x,l⟩ := a
    obtain ⟨_,_,p',_,_,x',l'⟩ := d
    cases segment_unique p p' rfl
    cases StreamQueue.ARM64.unique x x'
    exact segment_unique l l' rfl
  next h => rw [if_neg h] at d; exact a.symm.trans d

theorem abortUnique {v : State} (a : AbortRun b s q v t) (d : AbortRun b s q v u) : t = u := by
  unfold AbortRun at a d
  split at a
  next h =>
    rw [if_pos h] at d
    obtain ⟨_,p,_,_,x⟩ := a
    obtain ⟨_,p',_,_,x'⟩ := d
    cases segment_unique p p' rfl
    exact StreamAbort.ARM64.unique x x'
  next h => rw [if_neg h] at d; exact a.symm.trans d

theorem unique (e : CallBoundary b s q) (a : Run b s t q) (d : Run b s u q) : t = u := by
  obtain ⟨_,_,_,_,_,x,y,z,v,r⟩ := a
  obtain ⟨_,_,_,_,_,x',y',z',v',r'⟩ := d
  cases AppStream.ARM64.unique e.lookupEntry x x'
  cases segment_unique y y' rfl
  cases queueUnique z z'
  cases abortUnique v v'
  exact segment_unique r r' rfl

theorem lookupBound (b : Word) (s : State) (q : Request) :
    (lookupTrace b s q).length ≤ 52 := by
  have leaf (x : State) : (Stream.ARM64.leafPath x q.row.streams).length ≤ 19 := by
    unfold Stream.ARM64.leafPath
    dsimp only
    repeat' split
    all_goals decide
  have suffix (x : State) : (AppStream.ARM64.suffixPath x q.row.streams).length ≤ 14 := by
    unfold AppStream.ARM64.suffixPath
    dsimp only
    repeat' split
    all_goals decide
  simp only [lookupTrace,AppStream.ARM64.fullTrace,Stream.ARM64.fullTrace,Stream.ARM64.leafTrace,
    AppStream.ARM64.suffixTrace,List.length_append,List.length_map,
    AppStream.ARM64.prefixTrace,Stream.ARM64.setupTrace,Stream.ARM64.returnTrace,
    List.length_range,List.length_cons,List.length_nil]
  have := leaf (AppStream.ARM64.invoke (b-80) (probe b s))
  have := suffix (probe b s)
  omega

theorem bound (e : CallBoundary b s q) :
    cost b s q ≤ 2800 + 6*q.queue.count + 942*q.abort.reset.nodes.length := by
  have a := lookupBound b s q
  have small : (selectPath q).length ≤ 16 := by
    unfold selectPath
    repeat' split
    all_goals decide
  have hq (h : Active q ∧ Fits q) : (queueTrace b s q).length ≤ 2640 + 6*q.queue.count :=
    StreamQueue.ARM64.bound (queueBoundary e h.1 h.2)
  have ha (h : Reject q) : (abortTrace b s q).length ≤ 65 + 942*q.abort.reset.nodes.length := by
    obtain ⟨_,_,lim,_⟩ := StreamAbort.ARM64.equal.termination _ _ _ (abortBoundary e h)
    exact lim
  simp only [cost,stages,List.length_append,show startPath.length = 7 from rfl,
    show exitPath.length = 3 from rfl]
  split
  next h =>
    have := hq h
    simp only [List.length_append,show queuePath.length = 4 from rfl,List.length_cons,List.length_nil]
    split
    next r => have := ha r; rw [show abortPath.length = 6 from rfl]; omega
    next => simp only [List.length_nil]; omega
  next =>
    split
    next r => have := ha r; rw [show abortPath.length = 6 from rfl]; simp only [List.length_nil]; omega
    next => simp only [List.length_nil]; omega

end Libp2p.OnStreamWrite.ARM64
