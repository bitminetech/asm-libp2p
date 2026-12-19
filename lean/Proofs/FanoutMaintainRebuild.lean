import Proofs.FanoutMaintainBuffers

namespace Libp2p.FanoutMaintain
open Arm64

variable {a : Args} {m t : Memory} {i k : Nat} {rows next : Nat → Candidates.Row}

structure Rebuild (a : Args) (rows : Nat → Candidates.Row) (m : Memory) : Prop
    extends Retained a m where
  inputs : Candidates.Inputs m.read64 m.read32 a.peers a.column {intake a.q with rows := rows}
  seed : Seed a m.read64 m.read8
  contents : Candidates.Contents m.read32 a.list (retained a.q)

theorem Rebuild.patch (g : Geometry a) (h : Rebuild a rows m) (hk : k < a.q.count)
    (op : Word → Word)
    (same : ∀ j, j ≠ k → next j = rows j)
    (hit : next k = {rows k with membership := op (rows k).membership}) :
    Rebuild a next (m.write64 (a.flags k) (op (m.read64 (a.flags k)))) := by
  let v := op (m.read64 (a.flags k))
  have keep := storePatch m (a.flags k) v
  have sub : a.q.stride*k+8 ≤ Candidates.columnBytes (initial a.q) := by
    have := g.columnFit hk
    omega
  have trans := keepStore m v (g.columnTransfer.left sub)
  have topic := keepStore m v (g.columnTopic.left sub)
  have drbg := keepStore m v (g.columnDrbg.left sub)
  have list := g.columnList.left sub
  have peers := g.peersColumn.flip.left sub
  refine ⟨h.toRetained.fields topic trans,?_,drbg.seed h.seed,?_⟩
  · intro j hj
    change j < a.q.count at hj
    obtain ⟨state,flags,stream,score,membership,backoff⟩ := h.inputs j hj
    change m.read64 (a.flags j) = (rows j).membership at membership
    have table := peers.right (i := 184*j) (k := 184) (by omega)
    have st := (keep.half _ (table.right (i := 4) (by decide))).trans state
    have fl := (keep.word _ (table.right (i := 72) (by decide))).trans flags
    have sr := (keep.word _ (table.right (i := 80) (by decide))).trans stream
    have sc := (keep.word _ (table.right (i := 160) (by decide))).trans score
    have bo := (keep.word _ (g.flagsBackoff hk hj)).trans backoff
    change _ = (next j).state ∧ _ = (next j).flags ∧ _ = (next j).stream ∧
      _ = (next j).score ∧ (m.write64 (a.flags k) v).read64 (a.flags j) =
        (next j).membership ∧ _ = (next j).backoff
    by_cases eq : j = k
    · subst j
      rw [hit]
      exact ⟨st,fl,sr,sc,(RandomBlock.store_load _ _ _).trans (congrArg op membership),bo⟩
    · rw [same j eq]
      exact ⟨st,fl,sr,sc,(keep.word _ (g.flagsApart hk hj (Ne.symm eq))).trans membership,bo⟩
  · intro j x read
    have bound := Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp read).choose
      (Nat.le_trans (retained_bound a.q) g.count)
    exact (keep.half _ (list.right (i := 4*j) (by omega))).trans (h.contents j x read)

theorem Rebuild.clear (h : Rebuild a (clearedAt a.q i) m) (g : Geometry a)
    (hi : i < a.q.count) :
    Rebuild a (clearedAt a.q (i+1))
      (m.write64 (a.flags i) (m.read64 (a.flags i) &&& ~~~4)) := by
  apply patch g h hi (· &&& ~~~4)
  · intro j ne
    simp only [clearedAt,show j < i+1 ↔ j < i by omega]
  · simp [clearedAt,cleared,hi]

def survivor (q : Request) (i : Nat) := (retained q)[i]?.getD 0

theorem Rebuild.keep (h : Rebuild a (keptAt a.q i) m) (g : Geometry a)
    (hi : i < (retained a.q).length) :
    let p := a.flags (survivor a.q i).toNat
    Rebuild a (keptAt a.q (i+1)) (m.write64 p (m.read64 p ||| 4)) := by
  apply patch g h (kept_bound g.valid hi) (· ||| 4)
  · intro j ne
    rw [kept_step hi, mark, if_neg ne]
  · simp [kept_step hi,mark]

theorem Rebuild.item (h : Rebuild a rows m) (hi : i < (retained a.q).length) :
    m.read32 (a.item i) = survivor a.q i := by
  rw [survivor,List.getElem?_eq_getElem hi,Option.getD_some]
  exact h.contents _ _ (List.getElem?_eq_getElem hi)

theorem Rebuild.finish (h : Rebuild a (keptAt a.q (retained a.q).length) m) :
    Before a m := by
  rw [kept_complete] at h
  exact ⟨h.toRetained,h.inputs,h.seed⟩

theorem Before.done (h : Before a m) (full : goal a.q ≤ (retained a.q).length) :
    Output a m.read64 m.read32 := by
  obtain ⟨rows,size,counter⟩ := filled full
  simp only [Output,reference,rows,size,counter]
  exact ⟨h.inputs,h.size,h.used,h.seed.1⟩

end Libp2p.FanoutMaintain
