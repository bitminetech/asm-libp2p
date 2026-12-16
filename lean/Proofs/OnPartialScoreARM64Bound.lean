import Requirements.OnPartialScoreARM64Equal
import Proofs.OnPartialScoreARM64Complete
namespace Libp2p.OnPartialScore.ARM64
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

theorem findUnique {xs : List TopicFind.ARM64.Observation}
    (h : TopicFind.ARM64.ObservedRun b s xs t)
    (g : TopicFind.ARM64.ObservedRun b s xs u) : t = u := by
  induction h generalizing u with
  | done => cases g; rfl
  | next head _ ih =>
    cases g with
    | next other tail =>
      have det : ∀ {v w x : State} {e f},
          TopicFind.ARM64.ObservedStep b v e w →
          TopicFind.ARM64.ObservedStep b v f x → w = x := by
        intro _ _ _ _ _ a d
        cases a with
        | retire _ _ fetch _ =>
          cases d with
          | retire _ _ fetch2 _ => rw [Option.some.inj (fetch.symm.trans fetch2)]
      cases det head other
      exact ih tail

theorem pieceUnique {k : Block} {x : State}
    (h : Piece b s q x t k) (g : Piece b s q x u k) : t = u := by
  cases k with
  | code => exact segment_unique h g rfl
  | find => exact findUnique h.2.2.2.2.2 g.2.2.2.2.2
  | deliver =>
    have term : ScoreDelivery.ARM64.TerminationClaim := ScoreDelivery.ARM64.equal.termination
    obtain ⟨_,_,bound,uniq⟩ := term _ _ _ h.2.2.2.2.2.2.1
    exact (uniq _ h.2.2.2.2.2.2.2).trans (uniq _ g.2.2.2.2.2.2.2).symm
  | invalid =>
    have term : ScoreInvalid.ARM64.TerminationClaim := ScoreInvalid.ARM64.equal.termination
    obtain ⟨_,_,bound,uniq⟩ := term _ _ _ h.2.2.2.2.2.2.1
    exact (uniq _ h.2.2.2.2.2.2.2).trans (uniq _ g.2.2.2.2.2.2.2).symm
theorem chainUnique {ks : List Block} {x : State}
    (h : Chain b s q x t ks) (g : Chain b s q x u ks) : t = u := by
  induction ks generalizing x with
  | nil => exact Eq.trans (Eq.symm h) g
  | cons k ks ih =>
    obtain ⟨v,p,l⟩ := h
    obtain ⟨w,p',d⟩ := g
    cases pieceUnique p p'
    exact ih l d

def limit (q : Request) : Block → Nat
  | .code path => path.length
  | .find => (10 * q.key.count + 14) * q.key.entries.length + 16
  | .deliver => 38
  | .invalid => 40

theorem pieceCost {k : Block} (h : Piece b s q t u k) :
    (report b s q t k).cost ≤ limit q k := by
  cases k with
  | code => simp [limit,report,Record.cost]
  | find =>
    have term : TopicFind.ARM64.TerminationClaim := TopicFind.ARM64.equal.termination
    exact (term _ _ _ h.2.2.2.2.1).choose_spec.2.1
  | deliver =>
    have term : ScoreDelivery.ARM64.TerminationClaim := ScoreDelivery.ARM64.equal.termination
    obtain ⟨_,_,bound,uniq⟩ := term _ _ _ h.2.2.2.2.2.2.1
    exact bound
  | invalid =>
    have term : ScoreInvalid.ARM64.TerminationClaim := ScoreInvalid.ARM64.equal.termination
    obtain ⟨_,_,bound,uniq⟩ := term _ _ _ h.2.2.2.2.2.2.1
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
    ((route q).map (limit q)).sum ≤ 90 + (10 * q.key.count + 14) * q.key.entries.length + 16 := by
  simp only [route,checked,searched,scored,finish]
  repeat' first | split | (simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,limit,
    startPath,checkPath,findPath,inspectPath,preparePath,deliverPath,invalidPath,resumePath,exitPath,
    List.length_cons,List.length_nil]; omega)

end Libp2p.OnPartialScore.ARM64
