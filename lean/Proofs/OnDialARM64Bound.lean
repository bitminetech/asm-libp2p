import Requirements.OnDialARM64Equal
import Proofs.OnDialARM64Complete
namespace Libp2p.OnDial.ARM64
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
  | allocate => exact ConnNew.ARM64.unique h.2.2 g.2.2
  | free => exact ConnFree.ARM64.unique h.2.2.2 g.2.2.2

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
  | .code _ path => path.length
  | .allocate => 3925 + 11*q.allocation.table.heads.length
  | .free => 937

theorem pieceCost {k : Block} (h : Piece b s q t u k) :
    (report b s q t k).cost ≤ limit q k := by
  cases k with
  | code => simp [limit,report,Record.cost]
  | allocate =>
    have bound := ConnNew.ARM64.bound h.2.1
    simp only [report,Record.cost,List.length_map,limit]
    unfold ConnNew.ARM64.cost at bound
    by_cases need : ConnNew.needsHeap q.allocation <;> simpa only [need,if_true,if_false,List.length_nil] using bound
  | free => exact ConnFree.ARM64.bound h.2.2.2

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

theorem copyCost (q : Request) (k : Nat) :
    ((copying k).map (limit q)).sum = 5*k+1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [copying,List.map_cons,List.sum_cons,ih]
    simp [loopPath,limit]
    omega

theorem routeLimit (q : Request) :
    ((route q).map (limit q)).sum ≤ 4960 + 5*q.idLen + 11*q.allocation.table.heads.length := by
  simp only [route,finish]
  repeat' first | split | (simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,limit,
    startPath,resumePath,smallPath,failurePath,copyPath,tcpPath,checkPath,quicPath,List.map_append,List.sum_append,copyCost,undoPath,dialPath,exitPath,
    List.length_cons,List.length_nil]; omega)

end Libp2p.OnDial.ARM64
