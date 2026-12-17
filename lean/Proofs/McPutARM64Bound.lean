import Requirements.McPutARM64Equal
import Proofs.McPutARM64Complete
namespace Libp2p.McPut.ARM64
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

private theorem deterministic {b : Word} {x y z : State} {events : List IdxAdd.ARM64.Observation}
    (h : IdxAdd.ARM64.ObservedRun b x events y)
    (g : IdxAdd.ARM64.ObservedRun b x events z) : y = z := by
  induction h generalizing z with
  | done => cases g; rfl
  | next current _ ih =>
    cases g with
    | next other rest =>
      have same : ∀ {u v w : State} {ev ev2}, IdxAdd.ARM64.ObservedStep b u ev v →
          IdxAdd.ARM64.ObservedStep b u ev2 w → v = w := by
        intro u v w ev ev2 l r
        cases l with
        | retire i _ a =>
          cases r with
          | retire j _ d =>
            rw [a] at d
            rw [Option.some.inj d]
      cases same current other
      exact ih rest

theorem pieceUnique {k : Block} {x : State}
    (h : Piece b s q x t k) (g : Piece b s q x u k) : t = u := by
  cases k with
  | reset => exact segment_unique h g rfl
  | code => exact segment_unique h g rfl
  | add =>
    exact deterministic h.2.2 g.2.2
  | remove => exact McDropTail.ARM64.unique h.2.2.2 g.2.2.2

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
  | .reset => 4*q.tx
  | .code path => path.length
  | .add => 649 + 8*(2*q.capacity)
  | .remove => 960 + 1000*(2*q.capacity)

theorem pieceCost {k : Block} (h : Piece b s q t u k) :
    (report b s q t k).cost ≤ limit q k := by
  cases k with
  | reset =>
    suffices ∀ n, (clearedTrace b s q n).length = 4*n from Nat.le_of_eq (this q.tx)
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      have eq : clearedTrace b s q (n+1) = clearedTrace b s q n ++ loopTrace b s q n := by
        simp only [clearedTrace,List.range_succ,List.flatMap_append,List.flatMap_singleton]
      rw [eq,List.length_append,ih,show (loopTrace b s q n).length = 4 from rfl]
      omega
  | code => simp [limit,report,Record.cost]
  | add =>
    obtain ⟨_,_,bound,_⟩ := IdxAdd.ARM64.equal.termination _ _ _ _ h.2.1
    simp only [report,Record.cost,limit]
    simp only [insert] at bound ⊢
    omega
  | remove =>
    have bound := McDropTail.ARM64.bound h.2.2.1
    have slots : (dropRequest q).del.slots = 2*q.capacity := h.2.2.1.valid.slots
    rw [slots] at bound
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
    ((route q).map (limit q)).sum ≤ 1680 + 2016*q.capacity + 4*q.tx := by
  by_cases f : full q <;> by_cases w : wraps q <;>
    simp [route,finish,push,f,w,limit,startPath,dropPath,indexPath,reloadPath,fillPath,testPath,wrapPath,exitPath] <;>
    omega

end Libp2p.McPut.ARM64
