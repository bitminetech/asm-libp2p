import Requirements.OnDialX86_64Equal
import Proofs.OnDialX86_64Complete
namespace Libp2p.OnDial.X86_64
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
  | allocate => exact ConnNew.X86_64.unique h.2.2 g.2.2
  | free => exact ConnFree.X86_64.unique h.2.2.2 g.2.2.2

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
  | .code _ path => path.length
  | .allocate => 3926 + 11*q.allocation.table.heads.length
  | .free => 944

theorem pieceCost {k : Block} (h : Piece r b s q t u k) :
    (report b s q t k).cost ≤ limit q k := by
  cases k with
  | code => simp [limit,report,Record.cost]
  | allocate =>
    have bound := ConnNew.X86_64.bound h.2.1
    simp only [report,Record.cost,List.length_map,limit]
    unfold ConnNew.X86_64.cost at bound
    by_cases need : ConnNew.needsHeap q.allocation <;> simpa only [need,if_true,if_false,List.length_nil] using bound
  | free => exact ConnFree.X86_64.bound h.2.2.2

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

theorem copyCost (q : Request) (k : Nat) :
    ((copying k).map (limit q)).sum = 6*k+2 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [copying,List.map_cons,List.sum_cons,ih]
    simp [loopPath,limit]
    omega

theorem routeLimit (q : Request) :
    ((route q).map (limit q)).sum ≤ 4960 + 6*q.idLen + 11*q.allocation.table.heads.length := by
  simp only [route,finish]
  repeat' first | split | (simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,limit,
    startPath,resumePath,smallPath,failurePath,copyPath,tcpPath,checkPath,quicPath,List.map_append,List.sum_append,copyCost,undoPath,dialPath,exitPath,
    List.length_cons,List.length_nil]; omega)

end Libp2p.OnDial.X86_64
