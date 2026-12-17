import Requirements.StreamFreeARM64Equal
import Proofs.StreamFreeARM64Complete
namespace Libp2p.StreamFree.ARM64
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
  | reset => exact StreamReset.ARM64.unique h.2.2 g.2.2
  | rpc | proposals =>
    obtain ⟨_,_,_,_,det⟩ := HeapFree.ARM64.equal.termination _ _ _ h.2.1
    exact (det _ h.2.2).trans (det _ g.2.2).symm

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
  | .reset => 20 + 942*q.reset.nodes.length
  | .code path => path.length
  | .rpc | .proposals => 930

theorem pieceCost {k : Block} (h : Piece b s q t u k) :
    (report b s q t k).cost ≤ limit q k := by
  cases k with
  | reset => exact Nat.le_trans (StreamReset.ARM64.bound h.2.2) (by simp only [limit];omega)
  | code => simp [limit,report,Record.cost]
  | rpc | proposals => exact Nat.le_trans (HeapFree.ARM64.bound h.2.1) (by simp only [limit];omega)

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
    ((route q).map (limit q)).sum ≤ 2000 + 942*q.reset.nodes.length := by
  by_cases f : word (right q) = 0#64 <;> by_cases w : word (gossip q) = 0#64 <;>
    simp [route,detachPath,update,finish,f,w,limit,startPath,rpcPath,propsPath,restorePath,nextPath,ownerPath,gossipPath,exitPath] <;>
    omega

end Libp2p.StreamFree.ARM64
