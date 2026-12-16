import Requirements.OnPartialScoreX86_64Equal
import Proofs.OnPartialScoreX86_64Complete
namespace Libp2p.OnPartialScore.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 5200000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}


variable {m n : Mem}
open StreamQueue.X86_64 (weaken self)


theorem pieceUnique {k : Block} {x : Cpu}
    (h : Piece r b s q x t k) (g : Piece r b s q x u k) : t = u := by
  cases k with
  | code => exact segment_unique h g rfl
  | find =>
    have term : TopicFind.X86_64.TerminationClaim := TopicFind.X86_64.equal.termination
    obtain ⟨_,_,_,uniq,_⟩ := term _ _ _ _ h.2.2.2.2.1
    exact (uniq _ _ h.2.2.2.2.2).1.trans (uniq _ _ g.2.2.2.2.2).1.symm
  | deliver =>
    have term : ScoreDelivery.X86_64.TerminationClaim := ScoreDelivery.X86_64.equal.termination
    obtain ⟨_,_,bound,uniq⟩ := term _ _ _ _ h.2.2.2.2.2.2.1
    exact (uniq _ h.2.2.2.2.2.2.2).trans (uniq _ g.2.2.2.2.2.2.2).symm
  | invalid =>
    have term : ScoreInvalid.X86_64.TerminationClaim := ScoreInvalid.X86_64.equal.termination
    obtain ⟨_,_,bound,uniq⟩ := term _ _ _ _ h.2.2.2.2.2.2.1
    exact (uniq _ h.2.2.2.2.2.2.2).trans (uniq _ g.2.2.2.2.2.2.2).symm
theorem chainUnique {ks : List Block} {x : Cpu}
    (h : Chain r b s q x t ks) (g : Chain r b s q x u ks) : t = u := by
  induction ks generalizing x with
  | nil => exact Eq.trans (Eq.symm h) g
  | cons k ks ih =>
    obtain ⟨v,p,l⟩ := h
    obtain ⟨w,p',d⟩ := g
    cases pieceUnique p p'
    exact ih l d

def limit (q : Request) : Block → Nat
  | .code path => path.length
  | .find => (8 * q.key.count + 13) * q.key.entries.length + 15
  | .deliver => 49
  | .invalid => 40

theorem pieceCost {k : Block} (h : Piece r b s q t u k) :
    (report b s q t k).cost ≤ limit q k := by
  cases k with
  | code => simp [limit,report,Record.cost]
  | find =>
    have term : TopicFind.X86_64.TerminationClaim := TopicFind.X86_64.equal.termination
    exact (term _ _ _ _ h.2.2.2.2.1).choose_spec.2.1
  | deliver =>
    have term : ScoreDelivery.X86_64.TerminationClaim := ScoreDelivery.X86_64.equal.termination
    obtain ⟨_,_,bound,uniq⟩ := term _ _ _ _ h.2.2.2.2.2.2.1
    exact bound
  | invalid =>
    have term : ScoreInvalid.X86_64.TerminationClaim := ScoreInvalid.X86_64.equal.termination
    obtain ⟨_,_,bound,uniq⟩ := term _ _ _ _ h.2.2.2.2.2.2.1
    exact bound

theorem observe {ks : List Block} (h : Chain r b s q t u ks) :
    ∃ records, Observed r b s q t u ks records ∧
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
    ((route q).map (limit q)).sum ≤ 90 + (8 * q.key.count + 13) * q.key.entries.length + 15 := by
  simp only [route,checked,searched,scored,finish]
  repeat' first | split | (simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,limit,
    startPath,checkPath,findPath,inspectPath,preparePath,deliverPath,invalidPath,resumePath,exitPath,
    List.length_cons,List.length_nil]; omega)

end Libp2p.OnPartialScore.X86_64
