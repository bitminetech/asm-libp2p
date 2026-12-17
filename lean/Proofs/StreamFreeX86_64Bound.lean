import Requirements.StreamFreeX86_64Equal
import Proofs.StreamFreeX86_64Complete
namespace Libp2p.StreamFree.X86_64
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
  | reset => exact StreamReset.X86_64.unique h.2.2 g.2.2
  | rpc | proposals =>
    obtain ⟨_,_,_,_,det⟩ := HeapFree.X86_64.equal.termination _ _ _ _ h.2.1
    exact (det _ h.2.2).trans (det _ g.2.2).symm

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
  | .reset => 20 + 942*q.reset.nodes.length
  | .code path => path.length
  | .rpc | .proposals => 930

theorem pieceCost {k : Block} (h : Piece r b s q t u k) :
    (report b s q t k).cost ≤ limit q k := by
  cases k with
  | reset => exact Nat.le_trans (StreamReset.X86_64.bound h.2.2) (by simp only [limit];omega)
  | code => simp [limit,report,Record.cost]
  | rpc | proposals => exact Nat.le_trans (HeapFree.X86_64.bound h.2.1) (by simp only [limit];omega)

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
    ((route q).map (limit q)).sum ≤ 2000 + 942*q.reset.nodes.length := by
  by_cases f : word (right q) = 0#64 <;> by_cases w : word (gossip q) = 0#64 <;>
    simp [route,detachPath,update,finish,f,w,limit,startPath,rpcPath,propsPath,restorePath,nextPath,ownerPath,gossipPath,exitPath] <;>
    omega

end Libp2p.StreamFree.X86_64
