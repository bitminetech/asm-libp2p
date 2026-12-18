import Proofs.QuicEmitFits

namespace Libp2p.QuicEmit

theorem onPlan {q : Request} {s : Cursor} {a : Spot} {r : Result} {rs : List Record}
    {es : List Edge} (plan : Plan q a es r) (prior : Prefix q s rs a) (valid : Valid q s) :
    ∀ e ∈ es, Ready q e.cursor ∧ e.ok q := by
  induction plan generalizing rs with
  | done0 | done1 => simp
  | step e ok _ ih =>
    intro b hb
    rcases List.mem_cons.mp hb with rfl | tail
    · have same : b.src.cursor = b.cursor := by obtain ⟨op,c⟩ := b; cases op <;> rfl
      exact ⟨same ▸ valid _ _ prior,ok⟩
    · exact ih (.step e prior ok) b tail

end Libp2p.QuicEmit
