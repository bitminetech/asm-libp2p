import Proofs.OnSentARM64Call

namespace Libp2p.OnSent.ARM64

open Arm64
open MplexHeader (Span Disjoint subspan)
open MplexHeader.ARM64.Memory (Agree write64_canRead)
open VarintLength.ARM64 (read64_after_write64)

abbrev lookupMemory (base : Word) (s : State) (g : Conn.Geometry) : Memory :=
  Conn.ARM64.finalMemory (calleeEntryState base s) g

def resolved (s : State) (g : Conn.Geometry) : Nat :=
  Conn.lookup g (wordsAt s) (request s g).event.connection

theorem memory_agree_ready {base : Word} {s : State} {g : Conn.Geometry} {a : Word} {n : Nat}
    (separate : Disjoint a n (s.sp - 96) 48) (output : Disjoint a n (stackWord s 4) 8) :
    Agree (lookupMemory base s g) (calleeEntryState base s).mem a n := by
  intro p hp
  apply Conn.ARM64.final_outside
  · rw [lookupFrame]
    exact separate p hp
  · exact output p hp

theorem memory_agree {base : Word} {s : State} {g : Conn.Geometry} {a : Word} {n : Nat}
    (separate : Disjoint a n (s.sp - 96) 96) : Agree (lookupMemory base s g) s.mem a n := by
  apply Agree.trans _ (spent_agree s 4 separate)
  exact memory_agree_ready (fun p here there => separate p here (low_frame there))
    (fun p here there => separate p here (out_in_frame s there))

theorem lookup_perm {base : Word} {s : State} {g : Conn.Geometry} (a : Word) :
    (lookupMemory base s g).perm a = s.mem.perm a := by
  rw [Conn.ARM64.final_perm]
  change (spills s).perm a = s.mem.perm a
  simp only [spills, Memory.write64, VarintLength.ARM64.write8_perm]

theorem lookup_read {base : Word} {s : State} {g : Conn.Geometry} {a : Word} {n : Nat}
    (grant : s.mem.canRead a n = true) : (lookupMemory base s g).canRead a n = true := by
  change (Conn.ARM64.finalMemory (calleeEntryState base s) g).canRead a n = true
  unfold Conn.ARM64.finalMemory
  apply write64_canRead
  apply Conn.ARM64.spent_canRead
  change (spills s).canRead a n = true
  unfold spills
  exact write64_canRead _ _ _ _ _
    (write64_canRead _ _ _ _ _ (write64_canRead _ _ _ _ _ (write64_canRead _ _ _ _ _ grant)))

theorem lookup_image {base : Word} {s : State} {extent : Nat} {g : Conn.Geometry}
    (e : Entry base s extent g) : HasImage base (lookupMemory base s g) := by
  intro i
  obtain ⟨align, executable, code⟩ := e.wrapper i
  have same := (memory_agree (base := base) (g := g) e.wrapperFrame).subspan
    (offset := 4 * i.val) (size := 4) (by have := i.isLt; omega)
  exact ⟨align, same.canExec.trans executable, same.read32.trans code⟩

private theorem distinct_stack_words (s : State) (i j : Fin 5) (different : i ≠ j) :
    Disjoint (stackWord s i.val) 8 (stackWord s j.val) 8 := by
  rintro a ⟨x, hx, ax⟩ ⟨y, hy, ay⟩
  have addresses : frame s + BitVec.ofNat 64 (8 * i.val + x) =
      frame s + BitVec.ofNat 64 (8 * j.val + y) := by
    simpa only [stackWord, BitVec.ofNat_add, BitVec.add_assoc] using ax.symm.trans ay
  have same := congrArg BitVec.toNat ((BitVec.add_right_inj (frame s)).mp addresses)
  have hi : 8 * i.val + x < 2^64 := by have := i.isLt; omega
  have hj : 8 * j.val + y < 2^64 := by have := j.isLt; omega
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at same
  exact different (Fin.ext (by omega))

private theorem separate_lower (s : State) (i : Fin 5) :
    Disjoint (stackWord s i.val) 8 (s.sp - 96) 48 := by
  have frameEq : s.sp - 96 + BitVec.ofNat 64 48 = frame s := by
    simp only [frame, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have apart := MplexHeader.partition (base := s.sp - 96) (left := 48) (right := 48) (by decide)
  rw [frameEq] at apart
  exact fun p here lower => apart p lower
    (subspan (show 8 * i.val + 8 ≤ 48 by have := i.isLt; omega) here)

private theorem other_spills (s : State) (i : Fin 4) (m : Memory) (writes : List (Fin 4))
    (different : i ∉ writes) :
    Agree (writes.foldl (spill s) m) m (stackWord s i.val) 8 := by
  induction writes generalizing m with
  | nil => exact fun _ _ => rfl
  | cons j tail ih =>
    have apart : Disjoint (stackWord s i.val) 8 (stackWord s j.val) 8 :=
      distinct_stack_words s ⟨i.val, by have := i.isLt; omega⟩ ⟨j.val, by have := j.isLt; omega⟩
        (fun eq => different (by simp [show i = j from Fin.ext (congrArg (Fin.val : Fin 5 → Nat) eq)]))
    exact (ih (spill s m j) (fun h => different (by simp [h]))).trans
      (Agree.write64 (fun _ _ => rfl) apart)

private theorem spilled_word (s : State) (i : Fin 4) (before after : List (Fin 4))
    (writes : [0, 1, 2, 3] = before ++ i :: after) (different : i ∉ after) :
    (spills s).read64 (stackWord s i.val) = saved s i := by
  rw [← spent_full]
  change (([0, 1, 2, 3] : List (Fin 4)).foldl (spill s) s.mem).read64 _ = _
  rw [writes, List.foldl_append, List.foldl_cons, (other_spills s i _ after different).read64]
  exact read64_after_write64 _ _ _

theorem saved_read (base : Word) (s : State) (g : Conn.Geometry) (i : Fin 4) :
    (lookupMemory base s g).read64 (stackWord s i.val) = saved s i := by
  have same := memory_agree_ready (base := base) (g := g)
    (separate_lower s ⟨i.val, by have := i.isLt; omega⟩)
    (distinct_stack_words s ⟨i.val, by have := i.isLt; omega⟩ 4 (by
      intro eq
      have nat := congrArg Fin.val eq
      have hi := i.isLt
      change i.val = 4 at nat
      omega))
  rw [same.read64]
  change (spills s).read64 _ = _
  obtain ⟨i, hi⟩ := i
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases cases with rfl | rfl | rfl | rfl
  · exact spilled_word s 0 [] [1, 2, 3] rfl (by decide)
  · exact spilled_word s 1 [0] [2, 3] rfl (by decide)
  · exact spilled_word s 2 [0, 1] [3] rfl (by decide)
  · exact spilled_word s 3 [0, 1, 2] [] rfl (by decide)

theorem resolved_word {base : Word} {s : State} {extent : Nat} {g : Conn.Geometry}
    (e : Entry base s extent g) :
    (lookupMemory base s g).read64 (stackWord s 4) = BitVec.ofNat 64 (resolved s g) := by
  let t := calleeEntryState base s
  have input : Conn.ARM64.handle t = (request s g).event.connection := by
    change (spills s).read64 (input s + 16#64) = _
    rw [← spent_full, ((spent_agree s 4 e.inputFrame).subspan
      (offset := 16) (size := 8) (by decide)).read64]
    rfl
  have reset :
      Conn.lookup g (fun off => Conn.ARM64.headerAt t (BitVec.ofNat 64 off))
        (request s g).event.connection = resolved s g := by
    unfold resolved Conn.lookup
    dsimp only
    split <;> rename_i hit
    · have h := e.valid.inState
      have cap : g.start + ((request s g).event.connection.toNat % 2^32) * Conn.stride + 8 ≤ extent := by
        unfold Conn.stride at h ⊢
        omega
      have data := ((spent_agree s 4 e.stateFrame).subspan cap).read64
      change (spent s 4).read64 (stateWord s _) = wordsAt s _ at data
      change (if ((spills s).read64 (stateWord s _)).toNat % 2 ^ 32 = _ ∧
          ((spills s).read64 (stateWord s _)).toNat / 2 ^ 32 ≠ 0 then _ else _) = _
      rw [← spent_full, data]
    · rfl
  change (Conn.ARM64.finalMemory t g).read64 (Conn.ARM64.output t) = _
  rw [Conn.ARM64.final_read, Conn.ARM64.result, input, reset]

theorem resolved_bound {s : State} {extent : Nat} {g : Conn.Geometry}
    (valid : Conn.Valid extent g) : resolved s g < 2^64 := by
  unfold resolved Conn.lookup
  dsimp only
  split <;> rename_i bound
  · split
    · have cap := valid.inState
      have fits := valid.extentFits
      unfold Conn.stride at *
      omega
    · decide
  · decide

end Libp2p.OnSent.ARM64
