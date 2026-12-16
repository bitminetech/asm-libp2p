import Requirements.YamuxStreamARM64Equal
import Proofs.YamuxStreamARM64Verify
namespace Libp2p.YamuxStream.ARM64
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

theorem resetUnique {xs : List MuxRst.ARM64.Access}
    (h : MuxRst.ARM64.Retires (MuxRst.ARM64.program b) xs s t)
    (g : MuxRst.ARM64.Retires (MuxRst.ARM64.program b) xs s u) : t = u := by
  induction h generalizing u with
  | done => cases g; rfl
  | next head _ ih =>
    cases g with
    | next other tail =>
      have det : ∀ {v w x : State} {e f},
          MuxRst.ARM64.ObservedStep (MuxRst.ARM64.program b) v w e →
          MuxRst.ARM64.ObservedStep (MuxRst.ARM64.program b) v x f → w = x := by
        intro _ _ _ _ _ a d
        cases a with
        | exec _ fetch _ _ =>
          cases d with
          | exec _ fetch2 _ _ => rw [Option.some.inj (fetch.symm.trans fetch2)]
      cases det head other
      exact ih tail

theorem pieceUnique {k : Block} {x : State}
    (h : Piece b s q x t k) (g : Piece b s q x u k) : t = u := by
  cases k with
  | code => exact segment_unique h g rfl
  | find => exact findUnique h.2.2.2.2.2 g.2.2.2.2.2
  | create => exact StreamNew.ARM64.unique h.2.2.2.2.2 g.2.2.2.2.2
  | reset => exact resetUnique h.2.2.2.2 g.2.2.2.2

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
  | .find _ => 13*q.chain.length + 12
  | .create => 1350 + 11*q.stream.table.heads.length
  | .reset => 10

theorem pieceCost {k : Block} (h : Piece b s q t u k) :
    (report b s q t k).cost ≤ limit q k := by
  cases k with
  | code => simp [limit,report,Record.cost]
  | find side =>
    have bnd : MuxFind.ARM64.TerminationClaim := MuxFind.ARM64.equal.termination
    have l := (bnd _ _ _ h.2.2.2.2.1).choose_spec.2.1
    exact l
  | create =>
    have l := StreamNew.ARM64.bound h.2.2.2.2.1
    simp only [report,Record.cost,List.length_map,limit]
    exact l
  | reset =>
    simp only [report,Record.cost,MuxRst.ARM64.callTrace,List.length_map,limit,MuxRst.ARM64.path]
    split <;> decide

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
    ((route q).map (limit q)).sum ≤ 1450 + 26*q.chain.length + 11*q.stream.table.heads.length := by
  simp only [route,incoming,ordinary,uniqueSyn,admitted,opened,rejected,queued,finish]
  repeat' first | split | (simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,limit,
    firstPath,branchPath,checkPath,otherPath,resumeOtherPath,duplicatePath,parityPath,backlogPath,makePath,testNewPath,ackPath,resetPath,resumeResetPath,rejectPath,exitPath,List.length_cons,List.length_nil]; omega)

end Libp2p.YamuxStream.ARM64
