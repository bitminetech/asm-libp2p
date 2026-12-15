import Requirements.PeerEvictX86_64Equal
import Proofs.PeerReleaseX86_64Equal

namespace Libp2p.PeerEvict.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights Preserved)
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
  obtain ⟨a,v,start,mid,_,stop⟩ := h
  obtain ⟨d,w,start',mid',_,stop'⟩ := g
  have eq := segment_unique start start' rfl
  subst d
  have same : v = w := by
    rcases mid with ⟨no,rfl⟩|⟨i,yes,cb,_,_,_,ret,inner⟩ <;>
      rcases mid' with ⟨no',rfl⟩|⟨j,yes',_,_,_,_,_,inner'⟩
    · rfl
    · simp [no] at yes'
    · simp [no'] at yes
    · have term : PeerRelease.X86_64.TerminationClaim := PeerRelease.X86_64.equal.termination
      obtain ⟨_,_,_,det,_⟩ := term _ _ _ _ cb
      unfold link at ret
      rw [ret] at det
      exact (det _ _ inner).1.trans (det _ _ inner').1.symm
  subst w
  exact segment_unique stop stop' rfl


end Libp2p.PeerEvict.X86_64
