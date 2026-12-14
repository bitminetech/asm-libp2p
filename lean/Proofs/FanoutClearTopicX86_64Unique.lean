import Proofs.FanoutClearTopicX86_64Schedule

namespace Libp2p.FanoutClearTopic.X86_64

open X86
open MplexHeader (Span)
open VarintLength.X86_64 (ambient)

set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

theorem wrapperCode (base : Val) (i : Fin 37) : Span base 123 (site base i.val) := by
  have fit : ∀ j : Fin 37, offsets[j.val]! < 123 := by decide +kernel
  exact ⟨_,fit i,rfl⟩

theorem Step.startsAt {base : Val} {s t : Cpu} {o : Event} (h : Step base s t o) :
    o.1 = s.rip := by
  cases h with
  | wrapper => rfl
  | peerTopic _ leafStep => cases leafStep; rfl

theorem Step.unique {base : Val} {s t u : Cpu} {o o' : Event}
    (e : Entry base origin) (a : Step base s t o) (b : Step base s u o') : t = u := by
  have ha := a.startsAt
  have hb := b.startsAt
  cases a with
  | wrapper i _ atPc fetched =>
    cases b with
    | wrapper j _ _ other =>
      rw [fetched] at other
      rw [Option.some.inj other]
    | peerTopic inside _ =>
      exact False.elim (e.wrapperLeaf _ ((hb.trans atPc) ▸ wrapperCode base i) inside)
  | peerTopic inside leafStep =>
    cases b with
    | wrapper j _ atPc fetched =>
      exact False.elim (e.wrapperLeaf _ ((ha.trans atPc) ▸ wrapperCode base j) inside)
    | peerTopic _ other =>
      cases leafStep with
      | exec i _ fetched =>
        cases other with
        | exec j _ otherFetch =>
          rw [fetched] at otherFetch
          rw [Option.some.inj otherFetch]

theorem Retires.unique {base : Val} {s t u : Cpu} {events : List Event}
    (e : Entry base origin) (run : Retires base events s t) (other : Retires base events s u) :
    t = u := by
  induction run generalizing u with
  | done => cases other; rfl
  | next edge tail ih =>
    cases other with
    | next that rest =>
      have same := edge.unique e that
      cases same
      exact ih rest

end Libp2p.FanoutClearTopic.X86_64
