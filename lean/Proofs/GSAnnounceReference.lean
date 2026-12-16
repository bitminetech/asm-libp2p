import Requirements.GSAnnounce
import Proofs.GSSendSubWords

namespace Libp2p.GSAnnounce

theorem outcome {q : Request} (v : Valid q) : Outcome q := by
  intro x h
  obtain ⟨topic,sub,_,_,ok⟩ := v.slots x h
  refine ⟨?_,fun nz => ⟨GSSendSub.outcome (ok nz),topic,sub⟩⟩
  rw [GSPush.readiness]
  unfold decision GsReady.reference
  split <;> simp

end Libp2p.GSAnnounce
