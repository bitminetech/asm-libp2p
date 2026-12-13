import Proofs.StreamAppendARM64Steps
import Proofs.StreamAppendReference
import Proofs.VarintLengthARM64Concurrency

namespace Libp2p.StreamAppend.ARM64

open Arm64
open MplexHeader (Span)
open VarintLength.ARM64 (write64_outside write8_allPerm)

set_option linter.unusedSimpArgs false

theorem write64_loaded {base p : BitVec 64} {m : Memory} (v : BitVec 64)
    (loaded : HasImage base m)
    (disjoint : ∀ (i : Fin 18) (j : Fin 4) (k : Fin 8),
      base + BitVec.ofNat 64 (4 * i.val) + BitVec.ofNat 64 j.val ≠ p + BitVec.ofNat 64 k.val) :
    HasImage base (m.write64 p v) := by
  intro i
  obtain ⟨aligned, executable, word⟩ := loaded i
  have cell (j : Fin 4) := write64_outside m p
    (base + BitVec.ofNat 64 (4 * i.val) + BitVec.ofNat 64 j.val) v (disjoint i j)
  have h0 := cell 0
  have h1 := cell 1
  have h2 := cell 2
  have h3 := cell 3
  change (m.write64 p v).cells (base + BitVec.ofNat 64 (4 * i.val) + 0#64) = m.cells (base + BitVec.ofNat 64 (4 * i.val) + 0#64) at h0
  change (m.write64 p v).cells (base + BitVec.ofNat 64 (4 * i.val) + 1#64) = m.cells (base + BitVec.ofNat 64 (4 * i.val) + 1#64) at h1
  change (m.write64 p v).cells (base + BitVec.ofNat 64 (4 * i.val) + 2#64) = m.cells (base + BitVec.ofNat 64 (4 * i.val) + 2#64) at h2
  change (m.write64 p v).cells (base + BitVec.ofNat 64 (4 * i.val) + 3#64) = m.cells (base + BitVec.ofNat 64 (4 * i.val) + 3#64) at h3
  simp only [BitVec.add_zero, BitVec.add_assoc] at h0 h1 h2 h3
  exact ⟨aligned, by simpa [Memory.canExec, Memory.allPerm, Memory.perm, BitVec.add_assoc, h0, h1, h2, h3] using executable,
    by simpa [Memory.read32, Memory.read8, BitVec.add_assoc, h0, h1, h2, h3] using word⟩

theorem imageAfterWrite {base : Word} {i : Input} {s : State} (e : Entry base i s)
    {m : Memory} (image : HasImage base m) {w : Word × Word} (allowed : w ∈ writes i) :
    HasImage base (m.write64 w.1 w.2) := by
  apply write64_loaded w.2 image
  intro k j b hit
  have state := writeSpan e.wellFormed allowed b
  apply (e.separate _ state).2.1
  refine ⟨4 * k.val + j.val, by omega, ?_⟩
  simpa only [BitVec.ofNat_add, BitVec.add_assoc] using hit.symm

theorem canWriteAfter (m : Memory) (a v b : Word) :
    (m.write64 a v).canWrite b 8 = m.canWrite b 8 := by
  simp [Memory.write64, Memory.canWrite, write8_allPerm]

theorem imageAtInitial {base : Word} {i : Input} {s t : State} (e : Entry base i s)
    (mem : t.mem = s.mem) : HasImage base t.mem := mem.symm ▸ e.loaded

end Libp2p.StreamAppend.ARM64

namespace Libp2p.StreamAppend.ARM64

open Arm64
open MplexHeader (Span)

theorem foldWordFrame (m : Memory) (words : List (Word × Word)) (a : Word)
    (far : ∀ w ∈ words, ¬ Span w.1 8 a) :
    (words.foldl (fun mem (p, v) => mem.write64 p v) m).cells a = m.cells a := by
  induction words generalizing m with
  | nil => rfl
  | cons w rest ih =>
    rcases w with ⟨p,v⟩
    change (rest.foldl (fun mem (p, v) => mem.write64 p v) (m.write64 p v)).cells a = _
    rw [ih (m.write64 p v) (fun q mem => far q (List.mem_cons_of_mem _ mem))]
    exact VarintLength.ARM64.write64_outside m p a v
      (fun j eq => far (p,v) List.mem_cons_self ⟨j.val, j.isLt, eq⟩)

theorem foldWordPerm (m : Memory) (words : List (Word × Word)) (a : Word) :
    (words.foldl (fun mem (p, v) => mem.write64 p v) m).perm a = m.perm a := by
  induction words generalizing m with
  | nil => rfl
  | cons w rest ih =>
    rcases w with ⟨p,v⟩
    change (rest.foldl (fun mem (p, v) => mem.write64 p v) (m.write64 p v)).perm a = _
    rw [ih]
    simp [Memory.write64, VarintLength.ARM64.write8_perm]

theorem readsSpan {i : Input} (v : i.Valid) (n : Nat) (a : Word) (k : Nat) (w : Bool)
    (seen : (a,k,w) ∈ data i n) (j : Fin k) :
    if w then loan i (address a j) else Span i.query 16 (address a j) ∨ Span i.state i.extent (address a j) := by
  by_cases out : 17 < n
  · have absent : data i n = [] := by
      unfold data
      split <;> first | rfl | omega
    rw [absent] at seen
    exact (List.not_mem_nil seen).elim
  have cases : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 ∨ n = 16 ∨ n = 17 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have eq := List.mem_singleton.mp seen
    cases eq
    exact Or.inl ⟨j.val, by have := j.isLt; omega, rfl⟩
  · have eq := List.mem_singleton.mp seen
    cases eq
    refine Or.inl ⟨8+j.val, by have := j.isLt; omega, ?_⟩
    simp [address, BitVec.ofNat_add, BitVec.add_assoc]
  · exact (List.not_mem_nil seen).elim
  · exact (List.not_mem_nil seen).elim
  · have eq := List.mem_singleton.mp seen
    cases eq
    exact Or.inr (tailSpan v j)
  · have eq := List.mem_singleton.mp seen
    cases eq
    exact Or.inr (bytesSpan v j)
  · have eq := List.mem_singleton.mp seen
    cases eq
    exact Or.inr (lengthSpan v j)
  · exact (List.not_mem_nil seen).elim
  · exact (List.not_mem_nil seen).elim
  · have eq := List.mem_singleton.mp seen
    cases eq
    exact ⟨(updatedLink i, i.incoming.offset), by simp [writes], ⟨j.val,j.isLt,rfl⟩⟩
  · exact (List.not_mem_nil seen).elim
  · exact (List.not_mem_nil seen).elim
  · have eq := List.mem_singleton.mp seen
    cases eq
    exact ⟨(updatedLink i, i.incoming.offset), by simp [writes], ⟨j.val,j.isLt,rfl⟩⟩
  · have eq := List.mem_singleton.mp seen
    cases eq
    exact ⟨(tailWord i, i.incoming.offset), by simp [writes,tailWord], ⟨j.val,j.isLt,rfl⟩⟩
  · exact (List.not_mem_nil seen).elim
  · have eq := List.mem_singleton.mp seen
    cases eq
    exact ⟨(countWord i, BitVec.ofNat 64 (pending (reference i))), by simp [writes,countWord], ⟨j.val,j.isLt,rfl⟩⟩
  · exact (List.not_mem_nil seen).elim
  · exact (List.not_mem_nil seen).elim

end Libp2p.StreamAppend.ARM64

namespace Libp2p.StreamAppend.ARM64

open Arm64
open VarintLength.ARM64 (read64_write64_disjoint read64_after_write64)

theorem disjointRead (m : Memory) {a b v : Word} (h : WordDisjoint a b) :
    (m.write64 b v).read64 a = m.read64 a :=
  read64_write64_disjoint m a b v h

theorem countAfter (i : Input) (m : Memory) :
    (referenceMemory i m).read64 (countWord i) = BitVec.ofNat 64 (pending (reference i)) := by
  exact read64_after_write64 _ _ _

theorem tailAfter (i : Input) (v : i.Valid) (m : Memory) :
    (referenceMemory i m).read64 (tailWord i) = last (reference i) := by
  have far : WordDisjoint (tailWord i) (countWord i) :=
    slotWords v (u := tailOffset) (z := bytesOffset) (by decide) (by decide) (by decide)
  change (((m.write64 (updatedLink i) i.incoming.offset).write64 (tailWord i) i.incoming.offset).write64 (countWord i) (BitVec.ofNat 64 (pending (reference i)))).read64 (tailWord i) = _
  rw [disjointRead _ far, read64_after_write64, lastAppend]

theorem headAfter (i : Input) (v : i.Valid) (m : Memory) (read : i.read = m.read64) :
    (referenceMemory i m).read64 (address i.slot headOffset) = first (reference i) := by
  have farTail : WordDisjoint (address i.slot headOffset) (tailWord i) :=
    slotWords v (u := headOffset) (z := tailOffset) (by decide) (by decide) (by decide)
  have farCount : WordDisjoint (address i.slot headOffset) (countWord i) :=
    slotWords v (u := headOffset) (z := bytesOffset) (by decide) (by decide) (by decide)
  change (((m.write64 (updatedLink i) i.incoming.offset).write64 (tailWord i) i.incoming.offset).write64 (countWord i) (BitVec.ofNat 64 (pending (reference i)))).read64 (address i.slot headOffset) = _
  rw [disjointRead _ farCount, disjointRead _ farTail]
  cases tail : i.queue.getLast? with
  | none =>
    have empty := List.getLast?_eq_none_iff.mp tail
    rw [show updatedLink i = address i.slot headOffset by simp [updatedLink,tail], read64_after_write64]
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

end Libp2p.StreamAppend.ARM64

namespace Libp2p.StreamAppend.ARM64

open Arm64
open VarintLength.ARM64 (read64_after_write64)

theorem linksAfter (i : Input) (v : i.Valid) (m : Memory) (initial : i.read = m.read64) :
    links i.state (referenceMemory i m).read64 (reference i) := by
  have unaffected {c : Chunk} (hc : c ∈ reference i) :
      (referenceMemory i m).read64 (address (i.state + c.offset) nextOffset) =
        (m.write64 (updatedLink i) i.incoming.offset).read64 (address (i.state + c.offset) nextOffset) := by
    have tail : WordDisjoint (address (i.state + c.offset) nextOffset) (tailWord i) :=
      (slotChunkWords v hc (u := tailOffset) (z := nextOffset) (by decide) (by decide)).symm
    have count : WordDisjoint (address (i.state + c.offset) nextOffset) (countWord i) :=
      (slotChunkWords v hc (u := bytesOffset) (z := nextOffset) (by decide) (by decide)).symm
    change ((m.write64 (updatedLink i) i.incoming.offset).write64 (tailWord i) i.incoming.offset
      |>.write64 (countWord i) (BitVec.ofNat 64 (pending (reference i)))).read64 _ = _
    rw [disjointRead _ count, disjointRead _ tail]
  apply appendLinks i.state i.read (referenceMemory i m).read64 i.queue i.incoming v.link
  · intro c hc
    rw [unaffected (List.mem_append_left _ (lastKnown hc)), updatedLink, hc]
    exact read64_after_write64 _ _ _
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

end Libp2p.StreamAppend.ARM64
