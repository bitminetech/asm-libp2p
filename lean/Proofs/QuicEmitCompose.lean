import Requirements.QuicEmitPrefix
import Proofs.QuicEmitSchedule

namespace Libp2p.QuicEmit

variable {S : Type} {q : Request} {s : Cursor} {rs : List Record}
  {x y z : S} {piece : Edge → S → S → Prop} {es : List Edge}
  {a : Spot} {r : Result} {inv : List Record → Spot → S → Prop}

def Step (q : Request) (s : Cursor) (inv : List Record → Spot → S → Prop)
    (piece : Edge → S → S → Prop) (e : Edge) : Prop :=
  ∀ rs, Prefix q s rs e.src → e.ok q → ∀ x, inv rs e.src x →
    ∃ y, piece e x y ∧ inv (rs ++ e.work q) (e.dst q) y

theorem compose (plan : Plan q a es r)
    (go : ∀ e ∈ es, Step q s inv piece e)
    (prior : Prefix q s rs a) (init : inv rs a x) :
    ∃ y, Chain piece x y es ∧ ∃ last : Cursor,
      last.flags = r.flags ∧
      ((r.full = 0 ∧ inv (rs ++ r.records) ⟨.done0,last⟩ y) ∨
       (r.full = 1 ∧ inv (rs ++ r.records) ⟨.done1,last⟩ y)) := by
  induction plan generalizing rs x with
  | done0 t => exact ⟨x,rfl,t,rfl,.inl ⟨rfl,by simpa [stop] using init⟩⟩
  | done1 t => exact ⟨x,rfl,t,rfl,.inr ⟨rfl,by simpa [blocked] using init⟩⟩
  | step e ok _ ih =>
    obtain ⟨u,ran,next⟩ := go e (.head _) rs prior ok x init
    obtain ⟨y,run,last,flags,done⟩ := ih (fun i hi => go i (.tail _ hi)) (.step e prior ok) next
    exact ⟨y,⟨u,ran,run⟩,last,flags,by simpa only [prepend,List.append_assoc] using done⟩

theorem deterministic (h : Chain piece x y es) (k : Chain piece x z es)
    (single : ∀ e ∈ es, ∀ x y z, piece e x y → piece e x z → y = z) : y = z := by
  induction es generalizing x with
  | nil => exact Eq.trans (Eq.symm h) k
  | cons e es ih =>
    obtain ⟨u,h₁,h₂⟩ := h
    obtain ⟨v,k₁,k₂⟩ := k
    have eq := single e (.head _) x u v h₁ k₁
    subst v
    exact ih h₂ k₂ fun i hi => single i (.tail _ hi)

theorem guarded (plan : Plan q a es r) :
    ∀ e ∈ es, e.ok q := by
  induction plan with
  | done0 | done1 => simp
  | step e ok _ ih =>
    intro a ha
    rcases List.mem_cons.mp ha with rfl | tail
    · exact ok
    · exact ih a tail

end Libp2p.QuicEmit
