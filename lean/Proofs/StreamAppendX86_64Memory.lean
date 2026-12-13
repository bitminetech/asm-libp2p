import Proofs.StreamAppendX86_64Suffix
import X86.Effects

namespace Libp2p.StreamAppend.X86_64

open X86
open VarintLength.X86_64 (may_readN writeN_outside)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2500000

def tailWord (i : Input) : Val := address i.slot tailOffset
def countWord (i : Input) : Val := address i.slot bytesOffset

theorem disjointRead (m : Mem) {a b v : Word} (h : WordDisjoint a b) :
    (m.writeSize .q b v).readSize .q a = m.readSize .q a := by
  apply may_readN
  intro i inner
  rw [Mem.writeSize,Size.bytes,writeN_outside _ _ _ _ 8]
  intro j outer eq
  exact h ⟨i,inner⟩ ⟨j,outer⟩ eq

theorem countAfter (i : Input) (m : Mem) :
    (referenceMemory i m).readSize .q (countWord i) = BitVec.ofNat 64 (pending (reference i)) := by
  rw [show (referenceMemory i m).readSize .q (countWord i) =
    (((m.writeSize .q (updatedLink i) i.incoming.offset).writeSize .q (tailWord i) i.incoming.offset).writeSize .q (countWord i) (BitVec.ofNat 64 (pending (reference i)))).readSize .q (countWord i) from rfl]
  exact readSize_writeSize_q _ _ _

theorem tailAfter (i : Input) (v : i.Valid) (m : Mem) :
    (referenceMemory i m).readSize .q (tailWord i) = last (reference i) := by
  have far : WordDisjoint (tailWord i) (countWord i) :=
    slotWords v (u := tailOffset) (z := bytesOffset) (by decide) (by decide) (by decide)
  change (((m.writeSize .q (updatedLink i) i.incoming.offset).writeSize .q (tailWord i) i.incoming.offset).writeSize .q (countWord i) (BitVec.ofNat 64 (pending (reference i)))).readSize .q (tailWord i) = _
  rw [disjointRead _ far, readSize_writeSize_q, lastAppend]

theorem headAfter (i : Input) (v : i.Valid) (m : Mem) (read : i.read = m.readSize .q) :
    (referenceMemory i m).readSize .q (address i.slot headOffset) = first (reference i) := by
  have farTail : WordDisjoint (address i.slot headOffset) (tailWord i) :=
    slotWords v (u := headOffset) (z := tailOffset) (by decide) (by decide) (by decide)
  have farCount : WordDisjoint (address i.slot headOffset) (countWord i) :=
    slotWords v (u := headOffset) (z := bytesOffset) (by decide) (by decide) (by decide)
  change (((m.writeSize .q (updatedLink i) i.incoming.offset).writeSize .q (tailWord i) i.incoming.offset).writeSize .q (countWord i) (BitVec.ofNat 64 (pending (reference i)))).readSize .q (address i.slot headOffset) = _
  rw [disjointRead _ farCount, disjointRead _ farTail]
  cases tail : i.queue.getLast? with
  | none =>
    have empty := List.getLast?_eq_none_iff.mp tail
    rw [show updatedLink i = address i.slot headOffset by simp [updatedLink,tail], readSize_writeSize_q]
    simp [reference, empty, first]
  | some c =>
    have hc := lastKnown tail
    have far : WordDisjoint (address i.slot headOffset) (updatedLink i) := by
      simpa only [updatedLink, tail] using slotChunkWords v (u := headOffset) (z := nextOffset)
        (c := c) (List.mem_append_left _ hc) (by decide) (by decide)
    rw [disjointRead _ far, ← read, v.head]
    cases q : i.queue with
    | nil => simp [q] at hc
    | cons h rest => simp [reference, first, q]

theorem linksAfter (i : Input) (v : i.Valid) (m : Mem) (initial : i.read = m.readSize .q) :
    links i.state ((referenceMemory i m).readSize .q) (reference i) := by
  have unaffected {c : Chunk} (hc : c ∈ reference i) :
      (referenceMemory i m).readSize .q (address (i.state + c.offset) nextOffset) =
        (m.writeSize .q (updatedLink i) i.incoming.offset).readSize .q (address (i.state + c.offset) nextOffset) := by
    have tail : WordDisjoint (address (i.state + c.offset) nextOffset) (tailWord i) :=
      (slotChunkWords v hc (u := tailOffset) (z := nextOffset) (by decide) (by decide)).symm
    have count : WordDisjoint (address (i.state + c.offset) nextOffset) (countWord i) :=
      (slotChunkWords v hc (u := bytesOffset) (z := nextOffset) (by decide) (by decide)).symm
    change ((m.writeSize .q (updatedLink i) i.incoming.offset).writeSize .q (tailWord i) i.incoming.offset
      |>.writeSize .q (countWord i) (BitVec.ofNat 64 (pending (reference i)))).readSize .q _ = _
    rw [disjointRead _ count, disjointRead _ tail]
  apply appendLinks i.state i.read ((referenceMemory i m).readSize .q) i.queue i.incoming v.link
  · intro c hc
    rw [unaffected (List.mem_append_left _ (lastKnown hc)), updatedLink, hc]
    exact readSize_writeSize_q m _ _
  · intro c hc notTail
    have member : c ∈ reference i := List.mem_append_left _ hc
    rw [unaffected member, initial]
    apply disjointRead
    cases tail : i.queue.getLast? with
    | none =>
      exact (List.not_mem_nil ((List.getLast?_eq_none_iff.mp tail) ▸ hc)).elim
    | some x =>
      have hx : x ∈ reference i := List.mem_append_left _ (lastKnown tail)
      have ne : c ≠ x := fun eq => notTail (eq ▸ tail)
      have apart := differentBlocks v.blocks member hx ne
      simpa only [updatedLink, tail] using
        chunkWords v member hx (u := nextOffset) (z := nextOffset) (by decide) (by decide) apart
  · exact queueDistinct v
  · have member : i.incoming ∈ reference i := by simp [reference]
    rw [unaffected member]
    have apart : WordDisjoint (address (i.state + i.incoming.offset) nextOffset) (updatedLink i) := by
      cases tail : i.queue.getLast? with
      | none =>
        simpa only [updatedLink, tail] using
          (slotChunkWords v member (u := headOffset) (z := nextOffset) (by decide) (by decide)).symm
      | some x =>
        have hq := lastKnown tail
        have hx : x ∈ reference i := List.mem_append_left _ hq
        have ne := Ne.symm (differentIncoming v hq)
        have far := differentBlocks v.blocks member hx ne
        simpa only [updatedLink, tail] using
          chunkWords v member hx (u := nextOffset) (z := nextOffset) (by decide) (by decide) far
    rw [disjointRead _ apart, ← initial]
    exact v.detached.1

end Libp2p.StreamAppend.X86_64
