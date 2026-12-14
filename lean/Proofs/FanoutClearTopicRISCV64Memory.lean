import Proofs.FanoutClearTopicRISCV64Advance

noncomputable section
namespace Libp2p.FanoutClearTopic.RISCV64

open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open QEvent.RISCV64 (Machine)
open VarintLength.RISCV64 (patchWord)
open ShellPollSet.RISCV64 (patchWord_outside)

set_option maxRecDepth 14000
set_option maxHeartbeats 2400000

theorem mappedState {c : Call} {p : Mapping} {s u v : Machine} (e : Entry c p s)
    (same : OutsideMemory c p u v) (off : Nat) (fit : off + 8 ≤ c.request.bytes) :
    mappedBytes (p.view u) (address c.request.state off) 8 =
      mappedBytes (p.view v) (address c.request.state off) 8 := by
  apply MplexHeader.RISCV64.mapped_equal
  intro j hj
  have bytes := same (p.physical (address (address c.request.state off) j))
    (fun b hb => e.frameState b hb _ (stateWordSpan e off fit j hj))
  exact congrArg (fun x : Option (BitVec 8) => x.getD 0) bytes

theorem patchFrame {c : Call} {p : Mapping} {s t : Machine} (e : Entry c p s)
    (i : Fin 8) (word : Address) :
    OutsideMemory c p (patchWord t (p.physical (c.slot i)) word) t := by
  intro a apart
  apply patchWord_outside
  intro j hj diff
  have contiguous := e.contiguous (c.slot i) (Or.inl ⟨i,rfl⟩) j hj
  exact apart _ (slotSpan e i j hj) (contiguous.trans diff.symm)

theorem patchMemAt (s t : Machine) (a v b : Address)
    (same : s.mem[b.toNat]? = t.mem[b.toNat]?) :
    (patchWord s a v).mem[b.toNat]? = (patchWord t a v).mem[b.toNat]? := by
  unfold patchWord
  generalize List.range 8 = offsets
  induction offsets generalizing s t with
  | nil => exact same
  | cons i tail ih =>
    apply ih
    change (s.mem.insert _ _)[b.toNat]? = (t.mem.insert _ _)[b.toNat]?
    simp only [Std.ExtHashMap.getElem?_insert, same]

theorem OutsideMemory.patch {c : Call} {p : Mapping} {s t : Machine}
    (same : OutsideMemory c p s t) (a word : Address) :
    OutsideMemory c p (patchWord s a word) (patchWord t a word) :=
  fun b avoid => patchMemAt s t a word b (same b avoid)

theorem savedAfterScratch {c : Call} {p : Mapping} {s t : Machine} (e : Entry c p s)
    (i : Fin 5) (j : Fin 8) (scratch : 5 ≤ j.val) (word : Address) :
    mappedBytes (p.view (patchWord t (p.physical (c.slot j)) word)) (c.slot i) 8 =
      mappedBytes (p.view t) (c.slot i) 8 := by
  have fit : i.val < 8 := by omega
  exact e.unchanged (Or.inl ⟨j,rfl⟩) word (slotDistinct e ⟨i,fit⟩ j (by
    intro same
    have bad := congrArg Fin.val same
    simp only at bad
    have := i.isLt
    omega))

theorem savedAfterState {c : Call} {p : Mapping} {s t : Machine} (e : Entry c p s)
    (i : Fin 5) (offset : Nat) (fits : offset + 8 ≤ c.request.bytes)
    (writable : c.writable (address c.request.state offset)) (word : Address) :
    mappedBytes (p.view (patchWord t (p.physical (address c.request.state offset)) word)) (c.slot i) 8 =
      mappedBytes (p.view t) (c.slot i) 8 := by
  have fit : i.val < 8 := by omega
  exact e.unchanged writable word (fun a ha b hb =>
    e.frameState _ (slotSpan e ⟨i,fit⟩ a ha) _ (stateWordSpan e offset fits b hb))

theorem initialOutsideMemory {c : Call} {p : Mapping} {s t : Machine} {save : Fin 5 → Address}
    (e : Entry c p s) (scan : ScanStart c p s t save) : OutsideMemory c p t s := by
  let write := fun (u : Machine) (j : Nat) =>
    if fit : j < 5 then patchWord u (p.physical (c.slot j)) (save ⟨j,fit⟩) else u
  intro a apart
  have preserve (is : List Nat) (u : Machine) :
      (is.foldl write u).mem[a.toNat]? = u.mem[a.toNat]? := by
    induction is generalizing u with
    | nil => rfl
    | cons i tail ih =>
      simp only [List.foldl_cons, ih]
      unfold write
      split
      · rename_i h
        exact patchFrame e ⟨i,by omega⟩ (save ⟨i,h⟩) a apart
      · rfl
  rw [scan.memory]
  exact preserve (List.range 5) s

theorem referenceStep (c : Call) (p : Mapping) (s : Machine) (n : Nat) :
    referenceMemory c p s (n + 1) =
      if member (c.request.flags n) then afterCount c p (referenceMemory c p s n) n
      else referenceMemory c p s n := by
  unfold referenceMemory
  rw [Input.updates]
  split
  · simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
    rfl
  · rfl

theorem headerFits {c : Call} {p : Mapping} {s : Machine} (e : Entry c p s)
    {o : Nat} (small : o + 8 ≤ 2008) : o + 8 ≤ c.request.bytes := by
  have start := e.geometry.peerTopicLayout.offsetAfterHeader
  have fit := e.geometry.peerTopicLayout.tableFits
  unfold PeerTopicAt.stateHeaderSize at start
  omega

theorem headerBeforeFlags {i : Input} (g : i.Geometry) (n : Nat) : 2008 ≤ i.flagsOffset n := by
  have start := g.peerTopicLayout.offsetAfterHeader
  unfold PeerTopicAt.stateHeaderSize at start
  unfold Input.flagsOffset PeerTopicAt.slotOffset
  omega

theorem headerBeforeCount {i : Input} (g : i.Geometry) : 2008 ≤ i.topicOffset + fanoutCountField := by
  have start := g.topicLayout.offsetAfterHeader
  unfold TopicAt.stateHeaderSize at start
  rw [g.topicMatches]
  unfold TopicAt.slotOffset
  omega

theorem referenceHeader {c : Call} {p : Mapping} {s : Machine} (e : Entry c p s)
    (n : Nat) (bounded : n ≤ c.request.peers) (o : Nat) (small : o + 8 ≤ 2008) :
    mappedBytes (p.view (referenceMemory c p s n)) (address c.request.state o) 8 =
      c.request.read (address c.request.state o) := by
  induction n with
  | zero => exact e.stateWord o (headerFits e small)
  | succ n ih =>
    rw [referenceStep]
    split
    · let m := referenceMemory c p s n
      have valid : n < c.request.peers := by omega
      refine (e.unchanged (t := afterFlags c p m n) (Or.inr (Or.inr rfl)) _
        (stateWordsApart e o _ (headerFits e small) (countFits e.geometry)
          (.inl (Nat.le_trans small (headerBeforeCount e.geometry))))).trans ?_
      exact (e.unchanged (t := m) (Or.inr (Or.inl ⟨n,valid,rfl⟩)) _
        (stateWordsApart e o _ (headerFits e small) (flagsFits e.geometry valid)
          (.inl (Nat.le_trans small (headerBeforeFlags e.geometry n))))).trans (ih (by omega))
    · exact ih (by omega)

theorem referenceUnprocessed {c : Call} {p : Mapping} {s : Machine} (e : Entry c p s)
    (n k : Nat) (unprocessed : n ≤ k) (valid : k < c.request.peers) :
    mappedBytes (p.view (referenceMemory c p s n)) (c.request.flagsAddress k) 8 =
      c.request.flags k := by
  induction n with
  | zero => exact e.stateWord _ (flagsFits e.geometry valid)
  | succ n ih =>
    rw [referenceStep]
    split
    · let m := referenceMemory c p s n
      have before : n < k := by omega
      have h : n < c.request.peers := by omega
      refine (e.unchanged (t := afterFlags c p m n) (Or.inr (Or.inr rfl)) _
        (stateWordsApart e _ _ (flagsFits e.geometry valid) (countFits e.geometry)
          (Or.symm (countOutsideRow e.geometry valid)))).trans ?_
      exact (e.unchanged (t := m) (Or.inr (Or.inl ⟨n,h,rfl⟩)) _
        (stateWordsApart e _ _ (flagsFits e.geometry valid) (flagsFits e.geometry h)
          (.inr (distinctRows e.geometry before)))).trans (ih (by omega))
    · exact ih (by omega)

theorem referenceCount {c : Call} {p : Mapping} {s : Machine} (e : Entry c p s)
    (n : Nat) (bounded : n ≤ c.request.peers) :
    mappedBytes (p.view (referenceMemory c p s n)) c.request.countAddress 8 =
      BitVec.ofNat 64 (c.request.remaining n) := by
  induction n with
  | zero => exact (e.stateWord _ (countFits e.geometry)).trans (initialCount e.geometry)
  | succ n ih =>
    rw [referenceStep]
    cases selected : member (c.request.flags n) with
    | true =>
      simp only [if_true]
      exact MplexHeader.RISCV64.mapped_saved_word p _ _ _
        (e.contiguous c.request.countAddress (Or.inr (Or.inr rfl)))
    | false =>
      simp only [Bool.false_eq_true, if_false]
      have same := remainingStep (show n < c.request.peers by omega)
      simp [selected] at same
      rw [ih (by omega), show c.request.remaining n = c.request.remaining (n + 1) by omega]

end Libp2p.FanoutClearTopic.RISCV64
