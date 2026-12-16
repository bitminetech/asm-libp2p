import Requirements.OnStreamWriteX86_64Equal
import Proofs.OnStreamWriteX86_64Verify
namespace Libp2p.OnStreamWrite.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 2600000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}


variable {m n : Mem}
attribute [local instance] AppStream.X86_64.fixedPlacement AppStream.X86_64.fixedStream
open StreamQueue.X86_64 (weaken self)

theorem queueUnique {v : Cpu} (a : QueueRun r b s q v t) (d : QueueRun r b s q v u) : t = u := by
  unfold QueueRun at a d
  split at a
  next h =>
    rw [if_pos h] at d
    obtain ⟨_,_,p,_,_,x,l⟩ := a
    obtain ⟨_,_,p',_,_,x',l'⟩ := d
    cases segment_unique p p' rfl
    cases StreamQueue.X86_64.unique x x'
    exact segment_unique l l' rfl
  next h => rw [if_neg h] at d; exact a.symm.trans d

theorem abortUnique {v : Cpu} (a : AbortRun r b s q v t) (d : AbortRun r b s q v u) : t = u := by
  unfold AbortRun at a d
  split at a
  next h =>
    rw [if_pos h] at d
    obtain ⟨_,p,_,_,x⟩ := a
    obtain ⟨_,p',_,_,x'⟩ := d
    cases segment_unique p p' rfl
    exact StreamAbort.X86_64.unique x x'
  next h => rw [if_neg h] at d; exact a.symm.trans d

theorem unique (e : Boundary r b s q) (a : Run r b s t q) (d : Run r b s u q) : t = u := by
  obtain ⟨_,_,_,_,_,x,y,z,v,r⟩ := a
  obtain ⟨_,_,_,_,_,x',y',z',v',r'⟩ := d
  cases AppStream.X86_64.unique e.lookupEntry x x'
  cases segment_unique y y' rfl
  cases queueUnique z z'
  cases abortUnique v v'
  exact segment_unique r r' rfl

theorem lookupBound (b : Word) (s : Cpu) (q : Request) :
    (lookupTrace b s q).length ≤ 52 := by
  have leaf (x : Cpu) (table : Slot.Table) : (Slot.X86_64.path x table).length ≤ 19 := by
    unfold Slot.X86_64.path
    repeat' split
    all_goals decide
  have suffix (x : Cpu) : (AppStream.X86_64.suffixPath x q.row.streams).length ≤ 14 := by
    unfold AppStream.X86_64.suffixPath
    dsimp only
    repeat' split
    all_goals decide
  have post := suffix (probe b s)
  simp only [lookupTrace,AppStream.X86_64.trace,Stream.X86_64.trace,Stream.X86_64.leafTrace,
    AppStream.X86_64.suffixTrace,List.length_append,List.length_map,Slot.X86_64.trace,
    AppStream.X86_64.prefixTrace,Stream.X86_64.setupTrace,
    List.length_range,List.length_cons,List.length_nil]
  generalize hx : Slot.X86_64.path _ _ = path
  have bound : path.length ≤ 19 := hx ▸ leaf _ _
  omega

theorem bound (e : Boundary r b s q) :
    cost b s q ≤ 2800 + 6*q.queue.count + 942*q.abort.reset.nodes.length := by
  have a := lookupBound b s q
  have small : (selectPath q).length ≤ 16 := by
    unfold selectPath
    repeat' split
    all_goals decide
  have hq (h : Active q ∧ Fits q) : (queueTrace b s q).length ≤ 2640 + 6*q.queue.count :=
    StreamQueue.X86_64.bound (queueBoundary e h.1 h.2)
  have ha (h : Reject q) : (abortTrace b s q).length ≤ 65 + 942*q.abort.reset.nodes.length := by
    obtain ⟨_,_,lim,_⟩ := StreamAbort.X86_64.equal.termination _ _ _ _ (abortBoundary e h)
    exact lim
  simp only [cost,stages,List.length_append,show startPath.length = 7 from rfl,
    show exitPath.length = 3 from rfl]
  split
  next h =>
    have := hq h
    simp only [List.length_append,show queuePath.length = 5 from rfl,List.length_cons,List.length_nil]
    split
    next r => have := ha r; rw [show abortPath.length = 5 from rfl]; omega
    next => simp only [List.length_nil]; omega
  next =>
    split
    next r => have := ha r; rw [show abortPath.length = 5 from rfl]; simp only [List.length_nil]; omega
    next => simp only [List.length_nil]; omega


end Libp2p.OnStreamWrite.X86_64
