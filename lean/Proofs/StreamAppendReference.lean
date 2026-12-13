import Reference.StreamAppend
import Proofs.MplexHeader

namespace Libp2p.StreamAppend

open MplexHeader (Span)

theorem lastNone (c : Chunk) (valid : c.live extent) : c.offset ≠ noneOffset := by
  obtain ⟨_,_,_,aligned,_,_,_⟩ := valid
  intro absent
  rw [absent] at aligned
  exact (by decide : noneOffset.toNat % 8 ≠ 0) aligned

theorem lastKnown {q : List Chunk} {c : Chunk} (get : q.getLast? = some c) : c ∈ q := by
  exact List.mem_of_getLast? get

theorem queueEmpty {i : Input} (v : i.Valid) :
    (last i.queue == noneOffset) = i.queue.isEmpty := by
  cases h : i.queue.getLast? with
  | none => simp [last, List.getLast?_eq_none_iff.mp h]
  | some c =>
    have member := lastKnown h
    have known := lastNone c (v.live c (List.mem_append_left _ member))
    have nonempty : i.queue ≠ [] := List.ne_nil_of_mem member
    have neq : (c.offset == noneOffset) = false := by simpa using known
    have ne : i.queue.isEmpty = false := by simpa using nonempty
    simp [last, h, neq, ne]

theorem extentFits {i : Input} (v : i.Valid) : i.extent ≤ 2^64 := by
  have fit := v.bounded.1
  omega

theorem streamField {i : Input} (v : i.Valid) (o : Nat) (fits : o + 8 ≤ streamSize) :
    i.stream.toNat + o + 8 ≤ i.extent := by
  obtain ⟨_,_,_,_,slot⟩ := v.slot
  omega

theorem chunkField {i : Input} (v : i.Valid) {chunk : Chunk}
    (belongs : chunk ∈ reference i) (offset : Nat) (fits : offset + 8 ≤ dataOffset) :
    chunk.offset.toNat + offset + 8 ≤ i.extent := by
  obtain ⟨_,_,_,_,block,room,_⟩ := v.live chunk belongs
  omega

theorem wordSpan (base u : Word) (extent off : Nat)
    (fits : u.toNat + off + 8 ≤ extent) :
    ∀ j : Fin 8, Span base extent (address (address (base + u) off) j) := by
  intro j
  refine ⟨u.toNat + off + j.val, by omega, ?_⟩
  simp [address, BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_assoc]

theorem linkSpan {i : Input} (v : i.Valid) (j : Fin 8) :
    Span i.state i.extent (address (updatedLink i) j) := by
  cases h : i.queue.getLast? with
  | none =>
    simp only [updatedLink, h]
    exact wordSpan i.state i.stream i.extent headOffset (streamField v _ (by decide)) j
  | some c =>
    simp only [updatedLink, h]
    exact wordSpan i.state c.offset i.extent nextOffset
      (chunkField v (List.mem_append_left _ (lastKnown h)) _ (by decide)) j

theorem tailSpan {i : Input} (v : i.Valid) (j : Fin 8) :
    Span i.state i.extent (address (address i.slot tailOffset) j) :=
  wordSpan i.state i.stream i.extent tailOffset (streamField v _ (by decide)) j

theorem bytesSpan {i : Input} (v : i.Valid) (j : Fin 8) :
    Span i.state i.extent (address (address i.slot bytesOffset) j) :=
  wordSpan i.state i.stream i.extent bytesOffset (streamField v _ (by decide)) j

theorem lengthSpan {i : Input} (v : i.Valid) (j : Fin 8) :
    Span i.state i.extent (address (address (i.state + i.incoming.offset) lengthOffset) j) :=
  wordSpan i.state i.incoming.offset i.extent lengthOffset (chunkField v (by simp [reference]) _ (by decide)) j

theorem writeSpan {i : Input} (v : i.Valid) {w : Word × Word} (inWrites : w ∈ writes i) (j : Fin 8) :
    Span i.state i.extent (address w.1 j) := by
  simp only [writes, List.mem_cons, List.not_mem_nil, or_false] at inWrites
  rcases inWrites with rfl | rfl | rfl
  · exact linkSpan v j
  · exact tailSpan v j
  · exact bytesSpan v j

theorem bytesRepresentable {i : Input} (v : i.Valid) :
    (BitVec.ofNat 64 (pending (reference i))).toNat = pending (reference i) := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  rw [pendingAppend i v]
  exact v.byteBound

end Libp2p.StreamAppend

namespace Libp2p.StreamAppend

theorem addressDisjoint {i : Input} (v : i.Valid) (x y : Word) (u z : Nat)
    (xb : x.toNat + u + 8 ≤ i.extent) (yb : y.toNat + z + 8 ≤ i.extent)
    (separate : x.toNat + u + 8 ≤ y.toNat + z ∨ y.toNat + z + 8 ≤ x.toNat + u) :
    ∀ j k : Fin 8, address (address (i.state + x) u) j ≠ address (address (i.state + y) z) k := by
  intro j k equal
  have w := congrArg BitVec.toNat equal
  have numbers (a : Word) (off : Nat) (b : Fin 8) (inside : a.toNat + off + 8 ≤ i.extent) :
      (address (address (i.state + a) off) b).toNat = i.state.toNat + a.toNat + off + b.val := by
    have bound := v.bounded.1
    have aj := b.isLt
    simp only [address, BitVec.toNat_add, BitVec.toNat_ofNat]
    repeat rw [Nat.mod_eq_of_lt (by omega)]
  rw [numbers x u j xb, numbers y z k yb] at w
  omega

end Libp2p.StreamAppend

namespace Libp2p.StreamAppend

def WordDisjoint (a b : Word) : Prop :=
  ∀ j k : Fin 8, address a j ≠ address b k

theorem WordDisjoint.symm {a b : Word} (h : WordDisjoint a b) : WordDisjoint b a :=
  fun j k eq => h k j eq.symm

theorem slotWords {i : Input} (v : i.Valid) {u z : Nat}
    (uo : u + 8 ≤ streamSize) (zo : z + 8 ≤ streamSize) (apart : u + 8 ≤ z ∨ z + 8 ≤ u) :
    WordDisjoint (address i.slot u) (address i.slot z) :=
  addressDisjoint v i.stream i.stream u z (streamField v u uo) (streamField v z zo)
    (by omega)

theorem slotChunkWords {i : Input} (v : i.Valid) {u z : Nat} {c : Chunk}
    (member : c ∈ reference i) (uo : u + 8 ≤ streamSize) (zo : z + 8 ≤ dataOffset) :
    WordDisjoint (address i.slot u) (address (i.state + c.offset) z) := by
  apply addressDisjoint v i.stream c.offset u z (streamField v u uo) (chunkField v member z zo)
  have site := v.slotApart c member
  have enough := (v.live c member).2.2.2.2.2.1
  simp only [apart, Chunk.block] at site
  omega

theorem chunkWords {i : Input} (v : i.Valid) {x y : Chunk} {u z : Nat}
    (memberX : x ∈ reference i) (memberY : y ∈ reference i)
    (uo : u + 8 ≤ dataOffset) (zo : z + 8 ≤ dataOffset) (separate : apart x.block y.block) :
    WordDisjoint (address (i.state + x.offset) u) (address (i.state + y.offset) z) := by
  apply addressDisjoint v x.offset y.offset u z (chunkField v memberX u uo) (chunkField v memberY z zo)
  have xFits := (v.live x memberX).2.2.2.2.2.1
  have yFits := (v.live y memberY).2.2.2.2.2.1
  simp only [apart, Chunk.block] at separate
  omega

theorem linkSlotWords {i : Input} (v : i.Valid) {o : Nat}
    (fits : o + 8 ≤ streamSize) (apart : headOffset + 8 ≤ o ∨ o + 8 ≤ headOffset) :
    WordDisjoint (updatedLink i) (address i.slot o) := by
  cases h : i.queue.getLast? with
  | none =>
    simpa only [updatedLink, h] using slotWords v (u := headOffset) (by decide) fits apart
  | some c =>
    have hc : c ∈ reference i := List.mem_append_left _ (lastKnown h)
    simpa only [updatedLink, h] using (slotChunkWords v (u := o) (z := nextOffset) hc fits (by decide)).symm

end Libp2p.StreamAppend

namespace Libp2p.StreamAppend

/-- The old links before the tail survive and the detached node closes the extended list. -/
theorem appendLinks (base : Word) (old new : Word → Word) (q : List Chunk) (incoming : Chunk)
    (linked : links base old q)
    (newTail : ∀ c, q.getLast? = some c →
      new (address (base + c.offset) nextOffset) = incoming.offset)
    (unchanged : ∀ c, c ∈ q → q.getLast? ≠ some c →
      new (address (base + c.offset) nextOffset) = old (address (base + c.offset) nextOffset))
    (noRepeat : q.Nodup)
    (endLink : new (address (base + incoming.offset) nextOffset) = noneOffset) :
    links base new (q ++ [incoming]) := by
  induction q with
  | nil => exact ⟨endLink, trivial⟩
  | cons c rest ih =>
    cases rest with
    | nil => exact ⟨newTail c rfl, endLink, trivial⟩
    | cons d remaining =>
      have restLast : (c :: d :: remaining).getLast? = (d :: remaining).getLast? := rfl
      have cNot : (c :: d :: remaining).getLast? ≠ some c := by
        intro h
        have hc := lastKnown (restLast.symm.trans h)
        exact (List.nodup_cons.mp noRepeat).1 hc
      exact ⟨(unchanged c List.mem_cons_self cNot).trans linked.1,
        ih linked.2 (fun r h => newTail r (restLast.trans h))
          (fun r mem h => unchanged r (List.mem_cons_of_mem _ mem)
            (fun g => h (restLast.symm.trans g)))
          (List.nodup_cons.mp noRepeat).2⟩

end Libp2p.StreamAppend

namespace Libp2p.StreamAppend

theorem apartSymm {x y : Nat × Nat} (h : apart x y) : apart y x := h.symm

theorem differentBlocks {q : List Chunk}
    (blocks : q.Pairwise (fun x y => apart x.block y.block))
    {x y : Chunk} (hx : x ∈ q) (hy : y ∈ q) (ne : x ≠ y) :
    apart x.block y.block := by
  induction q with
  | nil => exact (List.not_mem_nil hx).elim
  | cons c rest ih =>
    have head := (List.pairwise_cons.mp blocks).1
    have restBlocks := (List.pairwise_cons.mp blocks).2
    rcases List.mem_cons.mp hx with sameX | memX
    · rcases List.mem_cons.mp hy with sameY | memY
      · exact (ne (sameX.trans sameY.symm)).elim
      · rw [sameX]
        exact head _ memY
    · rcases List.mem_cons.mp hy with sameY | memY
      · rw [sameY]
        exact apartSymm (head _ memX)
      · exact ih restBlocks memX memY

theorem distinctChunks {i : Input} (v : i.Valid) : (reference i).Nodup := by
  apply List.Pairwise.imp_of_mem _ v.blocks
  intro c d hc _ h eq
  subst d
  have live := v.live c hc
  have cap := live.2.2.2.2.2.1
  simp only [apart, Chunk.block, or_self] at h
  unfold dataOffset at cap
  omega

theorem queueDistinct {i : Input} (v : i.Valid) : i.queue.Nodup := by
  have h := distinctChunks v
  exact (List.nodup_append.mp h).1

theorem differentIncoming {i : Input} (v : i.Valid) {c : Chunk} (hc : c ∈ i.queue) :
    c ≠ i.incoming := by
  have mem : c ∈ reference i := List.mem_append_left _ hc
  have final : i.incoming ∈ reference i := by simp [reference]
  have disj := (List.nodup_append.mp (distinctChunks v)).2.2
  intro same
  exact disj c hc i.incoming (by simp) same

end Libp2p.StreamAppend
