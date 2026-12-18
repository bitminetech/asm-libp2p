import Requirements.OnPartialSendX86_64Equal
import Proofs.OnPartialSendX86_64Complete
namespace Libp2p.OnPartialSend.X86_64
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
  | transmit => exact GSSendPartial.X86_64.unique h.2.2.2.2 g.2.2.2.2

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
  | .transmit f => 9000 + 8*(GSSendPartial.payload (packet q f)).length

theorem pieceCost {k : Block} (h : Piece r b s q t u k) :
    (report b s q t k).cost ≤ limit q k := by
  cases k with
  | code => simp [limit,report,Record.cost]
  | find =>
    have term : TopicFind.X86_64.TerminationClaim := TopicFind.X86_64.equal.termination
    exact (term _ _ _ _ h.2.2.2.2.1).choose_spec.2.1
  | transmit => exact GSSendPartial.X86_64.bound h.2.2.2.1.valid h.2.2.2.2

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
    ((route q).map (limit q)).sum ≤ 9064 + (8 * q.key.count + 13) * q.key.entries.length + 15 +
        8 * ((GSSendPartial.payload (packet q true)).length + (GSSendPartial.payload (packet q false)).length) := by
  simp only [route,validate,checked,negotiatedPath,eligible,searched,subscribedPath,fallback,launch,finish]
  repeat' first | split | (simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,limit,
    startPath,lookupPath,checkPath,flagsPath,cachePath,findPath,inspectPath,subscriptionPath,fullPath,metadataPath,shortPath,sendPath,exitPath,
    List.length_cons,List.length_nil]; omega)

end Libp2p.OnPartialSend.X86_64
