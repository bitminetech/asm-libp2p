import Proofs.StreamAppendRISCV64Branch
import Proofs.MplexHeaderRISCV64Boundary

namespace Libp2p.StreamAppend.RISCV64

open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open QEvent.RISCV64 (word)
open VarintLength.RISCV64 (patchWord)
open MplexHeader.RISCV64 (mapped_saved_word mapped_outside_word)

set_option maxRecDepth 8000
set_option maxHeartbeats 6000000

def WordIn (i : Input) (a : Word) : Prop :=
  ∀ j : Fin 8, MplexHeader.Span i.state i.extent (address a j)

theorem slotWordIn {i : Input} (v : i.Valid) {o : Nat} (fits : o + 8 ≤ streamSize) :
    WordIn i (address i.slot o) :=
  wordSpan i.state i.stream i.extent o (streamField v o fits)

theorem chunkWordIn {i : Input} (v : i.Valid) {c : Chunk}
    (mem : c ∈ reference i) {o : Nat} (fits : o + 8 ≤ dataOffset) :
    WordIn i (address (i.state + c.offset) o) :=
  wordSpan i.state c.offset i.extent o (chunkField v mem o fits)

@[irreducible] def patch (p : Placement) (m : Machine) (w : Word × Word) : Machine :=
  patchWord m (p.physical w.1) w.2

theorem disjointRead {c : Call} {p : Placement} {s : Machine} (e : Entry c p s)
    (m : Machine) {a : Word} (inState : WordIn c.input a) {w : Word × Word}
    (allowed : w ∈ writes c.input) (apart : WordDisjoint a w.1) :
    word p (patch p m w) a = word p m a := by
  unfold patch
  apply mapped_outside_word
  intro j hj k hk eq
  obtain ⟨u,hu,eqU⟩ := inState ⟨j,hj⟩
  obtain ⟨v,hv,eqV⟩ := writeSpan e.wellFormed allowed ⟨k,hk⟩
  change p.physical (address a j) = address (p.physical w.1) k at eq
  have uAddress : address a j = address c.input.state u := eqU
  have vAddress : address w.1 k = address c.input.state v := eqV
  rw [← e.contiguous w allowed k hk,uAddress,vAddress] at eq
  exact apart ⟨j,hj⟩ ⟨k,hk⟩ (uAddress.trans ((congrArg (address c.input.state) (e.unaliased u v hu hv eq)).trans vAddress.symm))

theorem ownRead {c : Call} {p : Placement} {s : Machine} (e : Entry c p s)
    (m : Machine) {w : Word × Word} (allowed : w ∈ writes c.input) :
    word p (patch p m w) w.1 = w.2 := by
  unfold patch
  exact mapped_saved_word p m w.1 w.2 (e.contiguous w allowed)

def tailWord (i : Input) : Word × Word := (address i.slot tailOffset, i.incoming.offset)
def countWord (i : Input) : Word × Word :=
  (address i.slot bytesOffset, BitVec.ofNat 64 (pending (reference i)))

theorem tailAllowed (i : Input) : tailWord i ∈ writes i := by simp [tailWord,writes]
theorem countAllowed (i : Input) : countWord i ∈ writes i := by simp [countWord,writes]

theorem referencePatches (i : Input) (p : Placement) (m : Machine) :
    referenceState i p m = patch p (patch p (patch p m (linkWord i)) (tailWord i)) (countWord i) := by
  simp only [referenceState,writes,patch,linkWord,tailWord,countWord,List.foldl_cons,List.foldl_nil]

theorem countAfter {c : Call} {p : Placement} {s : Machine} (e : Entry c p s) :
    word p (referenceState c.input p s) (countWord c.input).1 = (countWord c.input).2 := by
  rw [referencePatches]
  exact ownRead e _ (countAllowed c.input)

theorem tailAfter {c : Call} {p : Placement} {s : Machine} (e : Entry c p s) :
    word p (referenceState c.input p s) (tailWord c.input).1 = last (reference c.input) := by
  let i := c.input
  rw [referencePatches]
  change word p (patch p (patch p (patch p s (linkWord i)) (tailWord i)) (countWord i))
    (address i.slot tailOffset) = _
  rw [disjointRead e (patch p (patch p s (linkWord i)) (tailWord i))
    (slotWordIn e.wellFormed (o := tailOffset) (by decide))
    (countAllowed i)
    (slotWords e.wellFormed (u := tailOffset) (z := bytesOffset) (by decide) (by decide) (by decide))]
  have tail := ownRead e (patch p s (linkWord i)) (tailAllowed i)
  exact tail.trans (lastAppend i).symm

theorem headAfter {c : Call} {p : Placement} {s : Machine} (e : Entry c p s) :
    word p (referenceState c.input p s) (address c.input.slot headOffset) = first (reference c.input) := by
  let i := c.input
  let a := address i.slot headOffset
  let q := patch p s (linkWord i)
  have space := slotWordIn e.wellFormed (o := headOffset) (by decide)
  rw [referencePatches]
  change word p (patch p (patch p q (tailWord i)) (countWord i)) a = _
  rw [disjointRead e (patch p q (tailWord i)) space (countAllowed i)
      (slotWords e.wellFormed (u := headOffset) (z := bytesOffset) (by decide) (by decide) (by decide)),
    disjointRead e q space (tailAllowed i)
      (slotWords e.wellFormed (u := headOffset) (z := tailOffset) (by decide) (by decide) (by decide))]
  change word p (patch p s (linkWord i)) a = _
  cases tail : i.queue.getLast? with
  | none =>
    have empty := List.getLast?_eq_none_iff.mp tail
    have eq : a = (linkWord i).1 := by simp [a,linkWord,updatedLink,tail]
    rw [eq,ownRead e s (linkAllowed i)]
    simp [i,reference,show c.input.queue = [] from empty,first,linkWord]
  | some chunk =>
    have hc := lastKnown tail
    have far : WordDisjoint a (updatedLink i) := by
      simpa only [a,updatedLink,tail] using slotChunkWords e.wellFormed (u := headOffset) (z := nextOffset)
        (c := chunk) (List.mem_append_left _ hc) (by decide) (by decide)
    rw [disjointRead e s space (linkAllowed i) far, ← e.words, e.wellFormed.head]
    cases q : c.input.queue with
    | nil => simp [i,q] at hc
    | cons h rest => simp [reference,first,q]

theorem linksAfter {c : Call} {p : Placement} {s : Machine} (e : Entry c p s) :
    links c.input.state (word p (referenceState c.input p s)) (reference c.input) := by
  let i := c.input
  have unaffected {chunk : Chunk} (member : chunk ∈ reference i) :
      word p (referenceState i p s) (address (i.state + chunk.offset) nextOffset) =
      word p (patch p s (linkWord i))
        (address (i.state + chunk.offset) nextOffset) := by
    have space := chunkWordIn e.wellFormed member (o := nextOffset) (by decide)
    have farTail := (slotChunkWords e.wellFormed member (u := tailOffset) (z := nextOffset) (by decide) (by decide)).symm
    have farCount := (slotChunkWords e.wellFormed member (u := bytesOffset) (z := nextOffset) (by decide) (by decide)).symm
    rw [referencePatches,disjointRead e (patch p (patch p s (linkWord i)) (tailWord i)) space (countAllowed i) farCount,
      disjointRead e (patch p s (linkWord i)) space (tailAllowed i) farTail]
  apply appendLinks i.state i.read (word p (referenceState i p s)) i.queue i.incoming e.wellFormed.link
  · intro chunk hc
    rw [unaffected (List.mem_append_left _ (lastKnown hc))]
    have eq : address (i.state + chunk.offset) nextOffset = (linkWord i).1 := by simp [linkWord,updatedLink,hc]
    rw [eq]
    exact ownRead e s (linkAllowed i)
  · intro chunk hc notTail
    have member : chunk ∈ reference i := List.mem_append_left _ hc
    rw [unaffected member,e.words]
    apply disjointRead e s (chunkWordIn e.wellFormed member (o := nextOffset) (by decide)) (linkAllowed i)
    cases tail : i.queue.getLast? with
    | none =>
      exact (List.not_mem_nil ((List.getLast?_eq_none_iff.mp tail) ▸ hc)).elim
    | some x =>
      have hx : x ∈ reference i := List.mem_append_left _ (lastKnown tail)
      have ne : chunk ≠ x := fun eq => notTail (eq ▸ tail)
      have apart := differentBlocks e.wellFormed.blocks member hx ne
      simpa only [linkWord,updatedLink,tail] using
        chunkWords e.wellFormed member hx (u := nextOffset) (z := nextOffset) (by decide) (by decide) apart
  · exact queueDistinct e.wellFormed
  · have member : i.incoming ∈ reference i := by simp [reference]
    rw [unaffected member]
    have apart : WordDisjoint (address (i.state + i.incoming.offset) nextOffset) (updatedLink i) := by
      cases tail : i.queue.getLast? with
      | none =>
        simpa only [updatedLink, tail] using
          (slotChunkWords e.wellFormed member (u := headOffset) (z := nextOffset) (by decide) (by decide)).symm
      | some x =>
        have hq := lastKnown tail
        have hx : x ∈ reference i := List.mem_append_left _ hq
        have ne := Ne.symm (differentIncoming e.wellFormed hq)
        have far := differentBlocks e.wellFormed.blocks member hx ne
        simpa only [updatedLink, tail] using
          chunkWords e.wellFormed member hx (u := nextOffset) (z := nextOffset) (by decide) (by decide) far
    rw [disjointRead e s (chunkWordIn e.wellFormed member (o := nextOffset) (by decide)) (linkAllowed i) apart, ← e.words]
    exact e.wellFormed.detached.1

end Libp2p.StreamAppend.RISCV64
