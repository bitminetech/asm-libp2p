import Requirements.McPutX86_64Equal
import Proofs.McPutX86_64Complete
namespace Libp2p.McPut.X86_64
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
  | reset => exact segment_unique h g rfl
  | code => exact segment_unique h g rfl
  | add =>
    obtain ⟨f,_,_,det,_⟩ := IdxAdd.X86_64.equal.termination _ _ _ _ _ h.2.1
    exact (det _ _ h.2.2).1.trans (det _ _ g.2.2).1.symm
  | remove => exact McDropTail.X86_64.unique h.2.2.2 g.2.2.2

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
  | .reset => 4*q.tx
  | .code path => path.length
  | .add => 649 + 8*(2*q.capacity)
  | .remove => 960 + 1000*(2*q.capacity)

theorem pieceCost {k : Block} (h : Piece r b s q t u k) :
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
    obtain ⟨_,_,bound,_⟩ := IdxAdd.X86_64.equal.termination _ _ _ _ _ h.2.1
    simp only [report,Record.cost,limit]
    simp only [insert] at bound ⊢
    omega
  | remove =>
    have bound := McDropTail.X86_64.bound h.2.2.1
    have slots : (dropRequest q).del.slots = 2*q.capacity := h.2.2.1.valid.slots
    rw [slots] at bound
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
    ((route q).map (limit q)).sum ≤ 1680 + 2016*q.capacity + 4*q.tx := by
  by_cases f : full q <;> by_cases w : wraps q <;>
    simp [route,finish,push,f,w,limit,startPath,dropPath,indexPath,reloadPath,fillPath,testPath,wrapPath,exitPath] <;>
    omega

end Libp2p.McPut.X86_64
