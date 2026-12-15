import Requirements.SeenFindX86_64Equal
import Proofs.IdxFindX86_64Equal

namespace Libp2p.SeenFind.X86_64
open X86 hiding Region
open IdxFind (Request DataAt cell record proposal SameLayout)
open IdxFind.X86_64 (Rights Preserved)
open VarintPut.X86_64 (Region Observation Within)

private theorem segment_unique {r : Rights} {b : Val} {s t u : Cpu} {xs ys : List Observation}
    (h : Segment r b s xs t) (g : Segment r b s ys u) (len : xs.length = ys.length) : t = u := by
  induction h generalizing u ys with
  | stop => cases g <;> simp_all
  | next i pc live fetch grant exec rest ih =>
    cases g with
    | stop => simp at len
    | next j _ _ fetch' _ _ rest' =>
      have same := Option.some.inj (fetch.symm.trans fetch')
      rw [← same] at rest'
      exact ih rest' (Nat.succ.inj len)

theorem unique {r : Rights} {b : Val} {s t u : Cpu} {q : Request}
    (h : Run r b s t q) (g : Run r b s u q) : t = u := by
  obtain ⟨a,b',start,cb,ret,mid,_,stop⟩ := h
  obtain ⟨d,f,start',_,_,mid',_,stop'⟩ := g
  have eq := segment_unique start start' rfl
  subst d
  have term : IdxFind.X86_64.TerminationClaim := IdxFind.X86_64.equal.termination
  obtain ⟨_,_,_,det,_⟩ := term _ _ _ _ cb
  unfold link at ret
  rw [ret] at det
  have eq := (det _ _ mid).1.trans (det _ _ mid').1.symm
  subst f
  exact segment_unique stop stop' rfl

end Libp2p.SeenFind.X86_64
