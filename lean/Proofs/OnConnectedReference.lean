import Requirements.OnConnected

namespace Libp2p.OnConnected

theorem length (q : Request) : (wire q).length = 28 := by
  change (wire ⟨0,⟨0,0⟩,0,0,0⟩).length = 28
  decide +kernel

theorem outcome (q : Request) : Outcome q := by
  refine ⟨length q,?_,?_,?_⟩
  · by_cases h : hit q <;> simp [status,h,fits,NoiseOut.capacity]
  · by_cases h : hit q <;> simp [status,h,fits,NoiseOut.capacity]
    omega
  · intro d
    unfold dialing at d
    rw [security,d,BitVec.or_assoc]
    rfl

end Libp2p.OnConnected
