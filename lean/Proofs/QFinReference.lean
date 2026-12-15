import Requirements.QFin
import Proofs.SlotReference
import Proofs.StreamRemoteFinReference

namespace Libp2p.QFin

theorem keyEq (q : Request) : key q = word (query q).key := by
  have h : (query q).key = (key q).toNat := (Slot.low32_nat q.id).symm
  rw [h,word,BitVec.ofNat_toNat,BitVec.setWidth_eq]

theorem keyBound (q : Request) : hasKey q ↔ (query q).key < (query q).geometry.count := by
  rw [hasKey,keyEq,BitVec.lt_def]
  exact (query q).keyBound

theorem indexBound (q : Request) : mapped q ↔ (query q).index.toNat < (query q).geometry.count :=
  (query q).indexBound

theorem recordEq (p : Word) (q : Request) : record p q = p + word (query q).slot := by
  have h : idx q = word q.index.toNat := by simp [idx,word,BitVec.zeroExtend]
  rw [record,h]
  simp [query,QStreamOf.Lookup.slot,StreamAt.slotOffset,StreamAt.streamStride,word,BitVec.ofNat_add,
    BitVec.ofNat_mul,BitVec.add_comm]

theorem entryEq (p : Word) (q : Request) : entry p q = p + word (query q).mapWord := by
  rw [entry,keyEq,BitVec.add_assoc,BitVec.shiftLeft_eq_mul_twoPow]
  simp [word,query,QStreamOf.Lookup.mapWord,QStreamOf.Lookup.key,QStreamBind.mapOffset,
    QStreamBind.mapStride,BitVec.ofNat_add,BitVec.ofNat_mul]
  rw [BitVec.shiftLeft_eq_mul_twoPow]; rfl

theorem liveEq (q : Request) : (query q).live ≠ 0 ↔ live q := by
  unfold live query Slot.high32
  simp only [ne_eq,BitVec.truncate_eq_setWidth]
  bv_omega

theorem selection (q : Request) : (query q).result = if hit q then (query q).slot else 0 := by
  simp only [hit,keyBound,indexBound,QStreamOf.Lookup.result,liveEq]
  have eq : ((query q).id = (query q).handle) ↔ same q := Iff.rfl
  simp only [eq]
  repeat' split <;> simp_all
  all_goals intros; omega

theorem nonzero {q : Request} (h : hit q) : (query q).slot ≠ 0 := by
  have lo := ((query q).record_fits ((indexBound q).mp h.2.1)).1
  change 2008 ≤ _ at lo
  omega

set_option linter.unusedSimpArgs false in
theorem outcome (q : Request) : Outcome q := by
  have sf := StreamRemoteFin.outcome (fin q)
  refine ⟨selection q,?_,?_,?_⟩
  · intro _
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_append]
    by_cases l : i < 32
    · simp [token,idx,hi,l,show ¬32 ≤ i by omega]
    · simp [token,idx,hi,l,show 32 ≤ i by omega,show i-32 < 32 by omega,
        show q.index.getLsbD i = false from BitVec.getLsbD_of_ge _ _ (by omega)]
      rfl
  · by_cases h : hit q
    · simp [status,selection,h,nonzero h]
      exact sf.1
    simp [status,selection,h]
  · intro failure M w s a m
    unfold status at failure
    unfold reference
    split
    · rfl
    · rename_i no
      rw [if_neg no] at failure
      exact sf.2.2.1 failure M w _ _ _

end Libp2p.QFin
