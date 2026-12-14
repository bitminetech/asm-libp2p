import Proofs.FanoutClearTopicX86_64Leaf
import Proofs.VarintLengthX86_64Concurrency

namespace Libp2p.FanoutClearTopic.X86_64

open X86
open MplexHeader (Span Disjoint subspan)
open MplexHeader.X86_64.Memory (Agree)
open VarintLength.X86_64 (ReadEq writeN_outside)

set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false

private theorem writeNDepends {m m' : Mem} {a : Val} (same : m.read a = m'.read a)
    (p v : Val) (n : Nat) : (m.writeN p v n).read a = (m'.writeN p v n).read a := by
  induction n generalizing m m' p v with
  | zero => exact same
  | succ n ih =>
    unfold Mem.writeN
    apply ih
    by_cases hit : a = p
    · subst a
      simp
    · simp [hit, same]

theorem writeNOn {m m' : Mem} {a p : Val} (v : Val) (n : Nat)
    (inside : Span p n a) : (m.writeN p v n).read a = (m'.writeN p v n).read a := by
  induction n generalizing m m' p v with
  | zero => obtain ⟨i,no,_⟩ := inside; omega
  | succ n ih =>
    obtain ⟨i, fit, hit⟩ := inside
    unfold Mem.writeN
    cases i with
    | zero =>
      apply writeNDepends
      have same : a = p := by simpa using hit
      subst a
      simp
    | succ j =>
      apply ih
      refine ⟨j, by omega, ?_⟩
      simpa only [Nat.succ_eq_add_one, Nat.add_comm j 1, BitVec.ofNat_add, ← BitVec.add_assoc] using hit

private theorem outsideWord (m : Mem) {a p : Val} (v : Val) (outside : ¬ Span p 8 a) :
    (m.writeSize .q p v).read a = m.read a :=
  writeN_outside m p a v 8 (fun i hi hit => outside ⟨i,hi,hit⟩)

theorem sameWord {m m' : Mem} (same : ReadEq m m') (p v : Val) :
    ReadEq (m.writeSize .q p v) (m'.writeSize .q p v) :=
  fun a => writeNDepends (same a) p v 8

theorem replaceWord (m : Mem) (p v v' : Val) :
    ReadEq ((m.writeSize .q p v).writeSize .q p v') (m.writeSize .q p v') := by
  intro a
  by_cases h : Span p 8 a
  · exact writeNOn v' 8 h
  · rw [outsideWord _ _ h, outsideWord _ _ h, outsideWord _ _ h]

theorem swapWords (m : Mem) (p q x y : Val) (apart : Disjoint p 8 q 8) :
    ReadEq ((m.writeSize .q p x).writeSize .q q y) ((m.writeSize .q q y).writeSize .q p x) := by
  intro a
  by_cases onP : Span p 8 a
  · rw [outsideWord _ _ (apart a onP)]
    exact writeNOn x 8 onP
  · rw [outsideWord _ _ onP]
    exact writeNDepends (outsideWord _ _ onP) q y 8

theorem scratchReadEq {m m' : Mem} (same : ReadEq m m') (base : Val) (s : Cpu) (n : Nat) :
    ReadEq (scratch base s m n) (scratch base s m' n) :=
  sameWord (sameWord (sameWord (sameWord same _ _) _ _) _ _) _ _

private def fourWrites (m : Mem) (p q r t v w x y : Val) : Mem :=
  (((m.writeSize .q p v).writeSize .q q w).writeSize .q r x).writeSize .q t y

private theorem fourWritesReplaces (m : Mem) (p q r t v w x y v' w' x' y' : Val) :
    ReadEq (fourWrites (fourWrites m p q r t v w x y) p q r t v' w' x' y')
      (fourWrites m p q r t v' w' x' y') := by
  intro a
  unfold fourWrites
  by_cases ht : Span t 8 a
  · exact writeNOn y' 8 ht
  rw [outsideWord _ _ ht, outsideWord _ _ ht]
  by_cases hr : Span r 8 a
  · exact writeNOn x' 8 hr
  rw [outsideWord _ _ hr, outsideWord _ _ hr]
  by_cases hq : Span q 8 a
  · exact writeNOn w' 8 hq
  rw [outsideWord _ _ hq, outsideWord _ _ hq]
  by_cases hp : Span p 8 a
  · exact writeNOn v' 8 hp
  rw [outsideWord _ _ hp, outsideWord _ _ hp, outsideWord _ _ ht, outsideWord _ _ hr,
    outsideWord _ _ hq, outsideWord _ _ hp]

theorem scratchReplaces (base : Val) (s : Cpu) (m : Mem) (prior n : Nat) :
    ReadEq (scratch base s (scratch base s m prior) n) (scratch base s m n) :=
  fourWritesReplaces m (slot s 1) (slot s 2) (slot s 0) (slot s 3) _ _ _ _ _ _ _ _

theorem scratchSwap (base : Val) (s : Cpu) (m : Mem) (n : Nat) (p v : Val)
    (outside : Disjoint (frame s) 72 p 8) :
    ReadEq ((scratch base s m n).writeSize .q p v) (scratch base s (m.writeSize .q p v) n) := by
  have one (i : Nat) (fit : i < 9) : Disjoint (slot s i) 8 p 8 :=
    fun a stack data => outside a (slotFrame s fit stack) data
  unfold scratch
  exact fun a => (swapWords _ _ _ _ _ (one 3 (by decide)) a).trans
    ((sameWord (swapWords _ _ _ _ _ (one 0 (by decide))) _ _ a).trans
    ((sameWord (sameWord (swapWords _ _ _ _ _ (one 2 (by decide))) _ _) _ _ a).trans
      (sameWord (sameWord (sameWord (swapWords _ _ _ _ _ (one 1 (by decide))) _ _) _ _) _ _ a)))

theorem memoryAfterBody {base : Val} {s t : Cpu} {n : Nat} (e : Entry base s)
    (h : Header base s t n) (valid : n < (input s).peers) :
    let m := scratch base s t.mem n
    let result := if member ((input s).flags n) then
      (m.writeSize .q ((input s).flagsAddress n) (clear ((input s).flags n))).writeSize .q
        (input s).countAddress (BitVec.ofNat 64 ((input s).remaining (n+1)))
      else m
    ReadEq result (activeMemory base s (n+1)) := by
  have scratchNow : ReadEq (scratch base s t.mem n) (scratch base s (writeWords (saveR13 s).mem (stateWrites s n)) n) := by
    have shifted := scratchReadEq h.memory base s n
    unfold activeMemory at shifted
    split at shifted
    · exact shifted
    · exact fun a => (shifted a).trans (scratchReplaces _ _ _ _ _ a)
  rw [activeMemory, if_neg (Nat.succ_ne_zero n)]
  have steps : stateWrites s (n+1) = stateWrites s n ++
      if member ((input s).flags n) then
        [((input s).flagsAddress n, clear ((input s).flags n)),
          ((input s).countAddress, BitVec.ofNat 64 ((input s).remaining (n+1)))]
      else [] := by cases hit : member ((input s).flags n) <;> simp [stateWrites, Input.updates, hit]
  rw [steps]
  have row : Disjoint (frame s) 72 ((input s).flagsAddress n) 8 :=
    fun a stack data => e.frameState a stack (subspan (flagsFits e.geometry valid) data)
  have count : Disjoint (frame s) 72 (input s).countAddress 8 :=
    fun a stack data => e.frameState a stack (subspan (countFits e.geometry) data)
  cases hit : member ((input s).flags n)
  · simpa [hit, Nat.add_sub_cancel] using scratchNow
  · simp only [hit, if_true, Bool.true_eq, Nat.add_sub_cancel]
    simp only [writeWords, List.foldl_append, List.foldl_cons, List.foldl_nil]
    intro a
    exact (sameWord (sameWord scratchNow _ _) _ _ a).trans
      ((sameWord (scratchSwap _ _ _ _ _ _ row) _ _ a).trans (scratchSwap _ _ _ _ _ _ count a))

end Libp2p.FanoutClearTopic.X86_64
