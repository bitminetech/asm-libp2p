import Proofs.McShiftARM64Loop
namespace Libp2p.McShift.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}

open SeenFind (AtByte)
variable {r : Row} {rs : List Row}


theorem loopUnique {c : Config} {x : State}
    (h : Loop b s c rs x t) (g : Loop b s c rs x u) : t = u := by
  induction rs generalizing x with
  | nil =>
    rw [Loop] at h g
    obtain ⟨a,f,l⟩ := h
    obtain ⟨a',f',l'⟩ := g
    cases segment_unique f f' rfl
    exact segment_unique l l' rfl
  | cons r rs ih =>
    rw [Loop] at h g
    obtain ⟨a,w,f,k,l⟩ := h
    obtain ⟨a',w',f',k',l'⟩ := g
    cases segment_unique f f' rfl
    cases segment_unique k k' rfl
    split at l
    · rename_i test
      rw [if_pos test] at l'
      obtain ⟨d,y,z,i,j,_,back,tail⟩ := l
      obtain ⟨d',y',z',i',j',_,back',tail'⟩ := l'
      cases segment_unique i i' rfl
      cases McDropTail.ARM64.unique j j'
      cases segment_unique back back' rfl
      exact ih tail tail'
    · rename_i test
      rw [if_neg test] at l'
      exact segment_unique l l' rfl

theorem unique (h : Run b s t q) (g : Run b s u q) : t = u := by
  obtain ⟨a,f,l⟩ := h
  obtain ⟨a',f',l'⟩ := g
  cases segment_unique f f' rfl
  exact loopUnique l l'

theorem bound (e : CallBoundary b s q) :
    (events b s q).length ≤ 16 + (1000 + 1000*(2*q.cfg.capacity))*q.rows.length := by
  obtain ⟨a,_,h⟩ := beginHeader e
  obtain ⟨_,_,_,_,_,_,bd⟩ := execute e e.valid.rows e.rows (Stable.refl _ _) h
  simp only [events,initial,List.length_append,List.length_cons,List.length_nil]
  omega

end Libp2p.McShift.ARM64
