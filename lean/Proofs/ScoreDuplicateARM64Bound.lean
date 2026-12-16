import Requirements.ScoreDuplicateARM64Equal
import Proofs.ScoreDuplicateARM64Complete
namespace Libp2p.ScoreDuplicate.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 5200000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}

open StreamReset.ARM64 (widen thenWrite Kept)

theorem pieceUnique {k : Block} {x : State}
    (h : Piece b s q x t k) (g : Piece b s q x u k) : t = u := by
  cases k with
  | code => exact segment_unique h g rfl
  | deliver =>
    have term : ScoreDelivery.ARM64.TerminationClaim := ScoreDelivery.ARM64.equal.termination
    obtain ⟨_,_,bound,uniq⟩ := term _ _ _ h.2.2.2.2.1
    exact (uniq _ h.2.2.2.2.2).trans (uniq _ g.2.2.2.2.2).symm
  | invalid =>
    have term : ScoreInvalid.ARM64.TerminationClaim := ScoreInvalid.ARM64.equal.termination
    obtain ⟨_,_,bound,uniq⟩ := term _ _ _ h.2.2.2.2.1
    exact (uniq _ h.2.2.2.2.2).trans (uniq _ g.2.2.2.2.2).symm
theorem chainUnique {ks : List Block} {x : State}
    (h : Chain b s q x t ks) (g : Chain b s q x u ks) : t = u := by
  induction ks generalizing x with
  | nil => exact Eq.trans (Eq.symm h) g
  | cons k ks ih =>
    obtain ⟨v,p,l⟩ := h
    obtain ⟨w,p',d⟩ := g
    cases pieceUnique p p'
    exact ih l d

def limit (_q : Request) : Block → Nat
  | .code path => path.length
  | .deliver => 38
  | .invalid => 40

theorem pieceCost {k : Block} (h : Piece b s q t u k) :
    (report b s q t k).cost ≤ limit q k := by
  cases k with
  | code => simp [limit,report,Record.cost]
  | deliver =>
    have term : ScoreDelivery.ARM64.TerminationClaim := ScoreDelivery.ARM64.equal.termination
    obtain ⟨_,_,bound,uniq⟩ := term _ _ _ h.2.2.2.2.1
    exact bound
  | invalid =>
    have term : ScoreInvalid.ARM64.TerminationClaim := ScoreInvalid.ARM64.equal.termination
    obtain ⟨_,_,bound,uniq⟩ := term _ _ _ h.2.2.2.2.1
    exact bound

theorem observe {ks : List Block} (h : Chain b s q t u ks) :
    ∃ records, Observed b s q t u ks records ∧
      (records.map Record.cost).sum ≤ (ks.map (limit q)).sum := by
  induction ks generalizing t with
  | nil => exact ⟨[],⟨h,rfl⟩,Nat.le_refl 0⟩
  | cons k ks ih =>
    obtain ⟨x,p,l⟩ := h
    obtain ⟨records,obs,cost⟩ := ih l
    refine ⟨_,⟨x,records,p,rfl,obs⟩,?_⟩
    simp only [List.map_cons,List.sum_cons]
    exact Nat.add_le_add (pieceCost p) cost

theorem routeLimit (q : Request) :
    ((route q).map (limit q)).sum ≤ 90 := by
  simp only [route,remember,judged,timed,delivered,rejectedPath,finish]
  repeat' first | split | (simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,limit,
    beginPath,readPath,checkPath,statusPath,windowPath,preparePath,deliverPath,resumePath,penaltyPath,invalidPath,skipPath,pendingPath,capacityPath,appendPath,exitPath,
    List.length_cons,List.length_nil]; omega)

end Libp2p.ScoreDuplicate.ARM64
