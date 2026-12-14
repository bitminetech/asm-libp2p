import Proofs.MsIsARM64Body

namespace Libp2p.MsIs.ARM64

open Arm64 Discv5.Baseline
open MplexHeader (Span Disjoint subspan)
open MplexHeader.ARM64.Memory (Agree)
open VarintLength.ARM64 (read64_after_write64)

theorem distinctWords (s : State) (i j : Fin 10) (diff : i ≠ j) :
    Disjoint (stackWord s i.val) 8 (stackWord s j.val) 8 := by
  rintro a ⟨u, hu, au⟩ ⟨v, hv, av⟩
  have joined : (protectedStack s).base + BitVec.ofNat 64 (8 * i.val + u) =
      (protectedStack s).base + BitVec.ofNat 64 (8 * j.val + v) := by
    simpa only [stackWord, BitVec.ofNat_add, BitVec.add_assoc] using au.symm.trans av
  have same := congrArg BitVec.toNat ((BitVec.add_right_inj (protectedStack s).base).mp joined)
  have hi := i.isLt
  have hj := j.isLt
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 8 * i.val + u < 2^64),
    Nat.mod_eq_of_lt (by omega : 8 * j.val + v < 2^64)] at same
  exact diff (Fin.ext (by omega))

theorem stackWordSeparate {base : Address} {s : State} (e : Entry base s) (i : Fin 10) :
    Disjoint (stackWord s i.val) 8 (output s) 8 := by
  intro a left right
  have apart := stackSeparate e (r := resultRegion s) (by simp) e.resultValid
  exact apart a right (subspan (by have := i.isLt; omega) left)

theorem savedWrite (s : State) (before after : List Write) (word : Write)
    (others : ∀ w ∈ after, Disjoint word.1 8 w.1 8) :
    ((before ++ word :: after).foldl writeOne s.mem).read64 word.1 = word.2 := by
  have unchanged (m : Memory) : Agree (after.foldl writeOne m) m word.1 8 := by
    induction after generalizing m with
    | nil => exact fun _ _ => rfl
    | cons w tail step =>
      exact (step (fun a found => others a (List.mem_cons_of_mem _ found)) (writeOne m w)).trans
        (Agree.write64 (fun _ _ => rfl) (others w List.mem_cons_self))
  rw [List.foldl_append, List.foldl_cons, (unchanged _).read64]
  exact read64_after_write64 _ _ _

theorem saved (base : Address) (s : State) (e : Entry base s) (i : Fin 8) :
    (written s 9).read64 (stackWord s (i.val + 2)) =
      ([s.readReg64 .x29, s.readReg64 .lr, 136, header s, count s, 0, held s - header s, count s] :
        List Address)[i.val]! := by
  rcases i with ⟨i, bound⟩
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply savedWrite s [] [(stackWord s 3, s.readReg64 .lr), (output s, 0), (stackWord s 4, 136), (stackWord s 5, header s), (stackWord s 6, count s), (stackWord s 7, 0), (stackWord s 8, held s - header s), (stackWord s 9, count s)] (stackWord s 2, s.readReg64 .x29)
    intro item present
    simp only [List.mem_cons, List.not_mem_nil, or_false] at present
    rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact distinctWords s 2 3 (by decide)
    · exact stackWordSeparate e 2
    · exact distinctWords s 2 4 (by decide)
    · exact distinctWords s 2 5 (by decide)
    · exact distinctWords s 2 6 (by decide)
    · exact distinctWords s 2 7 (by decide)
    · exact distinctWords s 2 8 (by decide)
    · exact distinctWords s 2 9 (by decide)
  · apply savedWrite s [(stackWord s 2, s.readReg64 .x29)] [(output s, 0), (stackWord s 4, 136), (stackWord s 5, header s), (stackWord s 6, count s), (stackWord s 7, 0), (stackWord s 8, held s - header s), (stackWord s 9, count s)] (stackWord s 3, s.readReg64 .lr)
    intro item present
    simp only [List.mem_cons, List.not_mem_nil, or_false] at present
    rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact stackWordSeparate e 3
    · exact distinctWords s 3 4 (by decide)
    · exact distinctWords s 3 5 (by decide)
    · exact distinctWords s 3 6 (by decide)
    · exact distinctWords s 3 7 (by decide)
    · exact distinctWords s 3 8 (by decide)
    · exact distinctWords s 3 9 (by decide)
  · apply savedWrite s [(stackWord s 2, s.readReg64 .x29), (stackWord s 3, s.readReg64 .lr), (output s, 0)] [(stackWord s 5, header s), (stackWord s 6, count s), (stackWord s 7, 0), (stackWord s 8, held s - header s), (stackWord s 9, count s)] (stackWord s 4, 136)
    intro item present
    simp only [List.mem_cons, List.not_mem_nil, or_false] at present
    rcases present with rfl | rfl | rfl | rfl | rfl
    · exact distinctWords s 4 5 (by decide)
    · exact distinctWords s 4 6 (by decide)
    · exact distinctWords s 4 7 (by decide)
    · exact distinctWords s 4 8 (by decide)
    · exact distinctWords s 4 9 (by decide)
  · apply savedWrite s [(stackWord s 2, s.readReg64 .x29), (stackWord s 3, s.readReg64 .lr), (output s, 0), (stackWord s 4, 136)] [(stackWord s 6, count s), (stackWord s 7, 0), (stackWord s 8, held s - header s), (stackWord s 9, count s)] (stackWord s 5, header s)
    intro item present
    simp only [List.mem_cons, List.not_mem_nil, or_false] at present
    rcases present with rfl | rfl | rfl | rfl
    · exact distinctWords s 5 6 (by decide)
    · exact distinctWords s 5 7 (by decide)
    · exact distinctWords s 5 8 (by decide)
    · exact distinctWords s 5 9 (by decide)
  · apply savedWrite s [(stackWord s 2, s.readReg64 .x29), (stackWord s 3, s.readReg64 .lr), (output s, 0), (stackWord s 4, 136), (stackWord s 5, header s)] [(stackWord s 7, 0), (stackWord s 8, held s - header s), (stackWord s 9, count s)] (stackWord s 6, count s)
    intro item present
    simp only [List.mem_cons, List.not_mem_nil, or_false] at present
    rcases present with rfl | rfl | rfl
    · exact distinctWords s 6 7 (by decide)
    · exact distinctWords s 6 8 (by decide)
    · exact distinctWords s 6 9 (by decide)
  · apply savedWrite s [(stackWord s 2, s.readReg64 .x29), (stackWord s 3, s.readReg64 .lr), (output s, 0), (stackWord s 4, 136), (stackWord s 5, header s), (stackWord s 6, count s)] [(stackWord s 8, held s - header s), (stackWord s 9, count s)] (stackWord s 7, 0)
    intro item present
    simp only [List.mem_cons, List.not_mem_nil, or_false] at present
    rcases present with rfl | rfl
    · exact distinctWords s 7 8 (by decide)
    · exact distinctWords s 7 9 (by decide)
  · apply savedWrite s [(stackWord s 2, s.readReg64 .x29), (stackWord s 3, s.readReg64 .lr), (output s, 0), (stackWord s 4, 136), (stackWord s 5, header s), (stackWord s 6, count s), (stackWord s 7, 0)] [(stackWord s 9, count s)] (stackWord s 8, held s - header s)
    intro item present
    simp only [List.mem_cons, List.not_mem_nil, or_false] at present
    subst item
    exact distinctWords s 8 9 (by decide)
  · apply savedWrite s [(stackWord s 2, s.readReg64 .x29), (stackWord s 3, s.readReg64 .lr), (output s, 0), (stackWord s 4, 136), (stackWord s 5, header s), (stackWord s 6, count s), (stackWord s 7, 0), (stackWord s 8, held s - header s)] [] (stackWord s 9, count s)
    intro item present
    cases present

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8000 in
theorem descriptorAtCall {base : Address} {s : State} (e : Entry base s) :
    ByteEquality.ARM64.descriptor (calleeInput base s) =
      ⟨136, header s, count s, 0, held s - header s⟩ := by
  have adj (k : Nat) : stackWord s 4 + BitVec.ofNat 64 (8 * k) = stackWord s (4 + k) := by
    unfold stackWord
    rw [Nat.mul_add, BitVec.ofNat_add, BitVec.add_assoc]
  change ByteEquality.ARM64.Descriptor.mk ((written s 9).read64 (stackWord s 4))
    ((written s 9).read64 (stackWord s 4 + 8#64)) ((written s 9).read64 (stackWord s 4 + 16#64))
    ((written s 9).read64 (stackWord s 4 + 24#64)) ((written s 9).read64 (stackWord s 4 + 32#64)) = _
  have a1 : stackWord s 4 + 8#64 = stackWord s 5 := adj 1
  have a2 : stackWord s 4 + 16#64 = stackWord s 6 := adj 2
  have a3 : stackWord s 4 + 24#64 = stackWord s 7 := adj 3
  have a4 : stackWord s 4 + 32#64 = stackWord s 8 := adj 4
  rw [a1, a2, a3, a4]
  have w0 : (written s 9).read64 (stackWord s 4) = 136 := saved base s e 2
  have w1 : (written s 9).read64 (stackWord s 5) = header s := saved base s e 3
  have w2 : (written s 9).read64 (stackWord s 6) = count s := saved base s e 4
  have w3 : (written s 9).read64 (stackWord s 7) = 0 := saved base s e 5
  have w4 : (written s 9).read64 (stackWord s 8) = held s - header s := saved base s e 6
  rw [w0, w1, w2, w3, w4]

end Libp2p.MsIs.ARM64
