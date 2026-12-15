import Proofs.OnStreamResetReference

namespace Libp2p.OnStreamReset

theorem inputAt {q : Request} {p a ev : Word} {before after : Word → Word}
    (v : Valid q) (h : found q) (e : Inputs before p ev q)
    (req : after a = word (OnStreamClose.slot q.row))
    (same : ∀ i, HeapFree.Slot q.reset.heap i → after (p+word i) = before (p+word i)) :
    StreamReset.Inputs after p a q.reset := by
  have flags : before (StreamReset.record p q.reset+24) = q.reset.flags := by
    rw [StreamReset.record,v.slot h,v.flags h]
    exact (e.1.2.2.2 h.1).2.2
  have ah : StreamReset.AtHead q.reset p q.reset.nodes before :=
    ⟨(v.queue h).members,(e.2 h).1,flags,(e.2 h).2⟩
  have out := ah.transfer (v.queue h) same
  exact ⟨by rw [req,v.slot h],out.2.2.1,out.2.1,out.2.2.2⟩

end Libp2p.OnStreamReset
