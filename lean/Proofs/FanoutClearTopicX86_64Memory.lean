import Proofs.FanoutClearTopicX86_64Calls
import Proofs.MplexHeaderX86_64

namespace Libp2p.FanoutClearTopic.X86_64

open X86
open MplexHeader (Span Disjoint subspan)
open MplexHeader.X86_64.Memory (Agree)

def stateWrites (s : Cpu) (n : Nat) : List (Val × Val) := (input s).updates n

theorem Agree.trans {m n o : Mem} {p : Val} {size : Nat}
    (h : Agree m n p size) (k : Agree n o p size) : Agree m o p size :=
  fun a span => (h a span).trans (k a span)

theorem Agree.subspan {m n : Mem} {p : Val} {extent offset size : Nat}
    (h : Agree m n p extent) (fits : offset + size ≤ extent) :
    Agree m n (p + BitVec.ofNat 64 offset) size :=
  fun a member => h a (MplexHeader.subspan fits member)

def writeWords (m : Mem) (words : List (Val × Val)) : Mem :=
  words.foldl (fun mem (p, v) => mem.writeSize .q p v) m

theorem words_agree (m : Mem) (words : List (Val × Val)) {p : Val} {n : Nat}
    (apart : ∀ w ∈ words, Disjoint p n w.1 8) :
    Agree (writeWords m words) m p n := by
  induction words generalizing m with
  | nil => exact fun _ _ => rfl
  | cons w rest ih =>
    exact Agree.trans (ih (m.writeSize .q w.1 w.2) (fun x h => apart x (List.mem_cons_of_mem _ h)))
      ((show Agree m m p n from fun _ _ => rfl).writeWord (apart w List.mem_cons_self))

theorem distinctOffsets {base : Val} {lo hi width size : Nat}
    (separate : lo + width ≤ hi) (extent : hi + size ≤ 2^64) :
    Disjoint (address base lo) width (address base hi) size := by
  rintro a ⟨j, jBound, ja⟩ ⟨k, kBound, ka⟩
  have same : BitVec.ofNat 64 (lo+j) = BitVec.ofNat 64 (hi+k) := by
    apply (BitVec.add_right_inj base).mp
    simpa [address, BitVec.ofNat_add, BitVec.add_assoc] using ja.symm.trans ka
  have jFit : lo+j < 2^64 := by omega
  have kFit : hi+k < 2^64 := by omega
  have eq := congrArg BitVec.toNat same
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt jFit, Nat.mod_eq_of_lt kFit] at eq
  omega

theorem writesInside {s : Cpu} (g : (input s).Geometry) {n : Nat}
    (bound : n ≤ (input s).peers) {w : Val × Val} (inWrites : w ∈ stateWrites s n)
    {a : Val} (inside : Span w.1 8 a) :
    Span (input s).state (input s).bytes a := by
  rcases intendedWrite inWrites with ⟨count, _⟩ | ⟨peer, prior, _, rfl⟩
  · rw [count] at inside
    exact subspan (countFits g) inside
  · exact subspan (flagsFits g (by omega : peer < (input s).peers)) inside

theorem prefixRow {s : Cpu} (g : (input s).Geometry) {n peer : Nat}
    (notVisited : n ≤ peer) (peerValid : peer < (input s).peers) (m : Mem) :
    Agree (writeWords m (stateWrites s n)) m ((input s).flagsAddress peer) 8 := by
  apply words_agree
  intro w inWrites
  have span : (input s).bytes ≤ 2^64 := by have := g.stateSpan; omega
  rcases intendedWrite inWrites with ⟨count, _⟩ | ⟨prior, priorBound, _, rfl⟩
  · rw [count]
    rcases countOutsideRow g peerValid with left | right
    · intro a row counter
      exact distinctOffsets left (Nat.le_trans (flagsFits g peerValid) span) a counter row
    · exact distinctOffsets right (Nat.le_trans (countFits g) span)
  · intro a cur previous
    have order : prior < peer := by omega
    exact distinctOffsets (distinctRows g order) (Nat.le_trans (flagsFits g peerValid) span)
      a previous cur

set_option maxHeartbeats 1500000 in
theorem countAfterPrefix {s : Cpu} (m : Mem)
    (init : m.readSize .q (input s).countAddress = BitVec.ofNat 64 ((input s).remaining 0))
    {n : Nat} (bound : n ≤ (input s).peers) :
    (writeWords m (stateWrites s n)).readSize .q (input s).countAddress =
      BitVec.ofNat 64 ((input s).remaining n) := by
  induction n with
  | zero => exact init
  | succ n ih =>
    have next : n < (input s).peers := by omega
    cases hit : member ((input s).flags n) with
    | false =>
      have same := remainingStep next
      simp only [hit, Bool.false_eq_true, if_false, Nat.add_zero] at same
      have unchanged : stateWrites s (n+1) = stateWrites s n := by simp [stateWrites, Input.updates, hit]
      rw [unchanged, ← same]
      exact ih (by omega)
    | true =>
      have more : stateWrites s (n+1) = stateWrites s n ++
          [((input s).flagsAddress n, clear ((input s).flags n)),
            ((input s).countAddress, BitVec.ofNat 64 ((input s).remaining (n+1)))] := by
        simp [stateWrites, Input.updates, hit]
      have last := readSize_writeSize_q
        ((writeWords m (stateWrites s n)).writeSize .q ((input s).flagsAddress n) (clear ((input s).flags n)))
        (input s).countAddress (BitVec.ofNat 64 ((input s).remaining (n+1)))
      rw [more, writeWords, List.foldl_append]
      exact last


theorem updatesFrame {s : Cpu} (g : (input s).Geometry) (m : Mem) {n width : Nat}
    (bound : n ≤ (input s).peers) {p : Val}
    (separate : Disjoint p width (input s).state (input s).bytes) :
    Agree (writeWords m (stateWrites s n)) m p width := by
  apply words_agree
  intro w written a kept touched
  exact separate a kept (writesInside g bound written touched)

theorem updatesHeader {s : Cpu} (g : (input s).Geometry) (m : Mem) {n : Nat}
    (bound : n ≤ (input s).peers) :
    Agree (writeWords m (stateWrites s n)) m (input s).state 2008 := by
  apply words_agree
  intro w inWrites
  have span : (input s).bytes ≤ 2^64 := by have := g.stateSpan; omega
  have peerTable := g.peerTopicLayout.offsetAfterHeader
  have topicTable := g.topicLayout.offsetAfterHeader
  change 2008 ≤ (input s).peerTopicTable at peerTable
  change 2008 ≤ (input s).topicTable at topicTable
  rcases intendedWrite inWrites with ⟨count, _⟩ | ⟨peer, prior, _, rfl⟩
  · rw [count]
    have start : 2008 ≤ (input s).topicOffset := by
      rw [g.topicMatches]
      unfold TopicAt.slotOffset
      omega
    simpa [Input.countAddress, address] using
      distinctOffsets (base := (input s).state) (lo := 0) (width := 2008)
        (hi := (input s).topicOffset + fanoutCountField) (size := 8)
        (by omega) (Nat.le_trans (countFits g) span)
  · have start : 2008 ≤ (input s).flagsOffset peer := by
      unfold Input.flagsOffset PeerTopicAt.slotOffset
      omega
    simpa [Input.flagsAddress, address] using
      distinctOffsets (base := (input s).state) (lo := 0) (width := 2008)
        (hi := (input s).flagsOffset peer) (size := 8)
        (by omega) (Nat.le_trans (flagsFits g (by omega : peer < (input s).peers)) span)


theorem nthRowAtStep {s : Cpu} (g : (input s).Geometry) (m : Mem) {n : Nat}
    (valid : n < (input s).peers)
    (initial : Agree m s.mem (input s).state (input s).bytes) :
    (writeWords m (stateWrites s n)).readSize .q ((input s).flagsAddress n) = (input s).flags n :=
  MplexHeader.X86_64.Memory.Agree.readWord
    (Agree.trans (prefixRow g (Nat.le_refl n) valid m) (Agree.subspan initial (flagsFits g valid)))

theorem stateHeaderFits {s : Cpu} (g : (input s).Geometry) :
    2008 ≤ (input s).bytes := by
  have table := g.topicLayout
  have start := table.offsetAfterHeader
  have fits := table.tableFits
  unfold TopicAt.stateHeaderSize at start
  omega

theorem countAtStep {s : Cpu} (g : (input s).Geometry) (m : Mem)
    (initial : Agree m s.mem (input s).state (input s).bytes) {n : Nat}
    (bound : n ≤ (input s).peers) :
    (writeWords m (stateWrites s n)).readSize .q (input s).countAddress =
      BitVec.ofNat 64 ((input s).remaining n) := by
  apply countAfterPrefix m _ bound
  have unchanged := MplexHeader.X86_64.Memory.Agree.readWord (Agree.subspan initial (countFits g))
  exact unchanged.trans (initialCount g)

end Libp2p.FanoutClearTopic.X86_64
