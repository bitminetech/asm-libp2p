import Requirements.ConnProposeMuxer

namespace Libp2p.ConnProposeMuxer

theorem length (q : Request) : (wire q).length = 34 := by
  unfold wire
  cases decide (mplex q) <;> decide +kernel

theorem outcome (q : Request) : Outcome q := by
  refine ⟨length q,?_,?_,?_⟩
  · simp [status, fits, NoiseOut.capacity]
  · simp [status, fits, NoiseOut.capacity]
    omega
  · have a : (q.flags ||| 16) &&& 128 = q.flags &&& 128 := by
      rw [BitVec.and_or_distrib_right]
      simp
    have b : ((q.flags ||| 16) ||| 128) &&& 128 = 128 := by
      apply BitVec.eq_of_getElem_eq
      intro i hi
      simp only [BitVec.getElem_and,BitVec.getElem_or]
      cases (128#64)[i] <;> simp
    unfold mplex updated sent
    by_cases y : yamux q
    · rw [if_pos y,a]
      simp [y]
    · rw [if_neg y,b]
      simp [y]

theorem readTable {get : Word → Byte} {p : Word} (q : Request) (h : Table get p)
    (i : Nat) (hi : i < 34) : get (address (source p q) i) = payload q i := by
  simpa [source,payload,wire] using h (decide (mplex q)) i hi

end Libp2p.ConnProposeMuxer
