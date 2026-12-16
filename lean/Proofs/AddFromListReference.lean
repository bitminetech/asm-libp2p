import Requirements.AddFromList
import Proofs.MeshAddReference

namespace Libp2p.AddFromList

theorem outcome {q : Request} (v : Valid q) : Outcome q := by
  intro x h
  obtain ⟨_,topic,now,_,ok⟩ := v.slots x h
  exact ⟨MeshAdd.outcome ok,topic,now⟩

end Libp2p.AddFromList
