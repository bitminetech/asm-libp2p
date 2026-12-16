import Requirements.YamuxStreamX86_64Equal
import Proofs.YamuxStreamX86_64Verify
namespace Libp2p.YamuxStream.X86_64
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


theorem resetUnique {xs : List MuxRst.X86_64.Event}
    (h : MuxRst.X86_64.Retires b xs s t)
    (g : MuxRst.X86_64.Retires b xs s u) : t = u := by
  induction h generalizing u with
  | done => cases g; rfl
  | next head _ ih =>
    cases g with
    | next other tail =>
      have det : ∀ {v w x : Cpu} {e f},
          MuxRst.X86_64.ObservedStep b v w e →
          MuxRst.X86_64.ObservedStep b v x f → w = x := by
        intro _ _ _ _ _ a d
        cases a with
        | exec _ _ fetch =>
          cases d with
          | exec _ _ fetch2 => rw [Option.some.inj (fetch.symm.trans fetch2)]
      cases det head other
      exact ih tail

theorem pieceUnique {k : Block} {x : Cpu}
    (h : Piece r b s q x t k) (g : Piece r b s q x u k) : t = u := by
  cases k with
  | code => exact segment_unique h g rfl
  | find => exact findUnique h.2.2.2.2.2 g.2.2.2.2.2
  | create => exact StreamNew.X86_64.unique h.2.2.2.2.2 g.2.2.2.2.2
  | reset => exact resetUnique h.2.2.2.2 g.2.2.2.2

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
  | .find _ => 13*q.chain.length + 12
  | .create => 1350 + 11*q.stream.table.heads.length
  | .reset => 10

theorem pieceCost {k : Block} (h : Piece r b s q t u k) :
    (report b s q t k).cost ≤ limit q k := by
  cases k with
  | code => simp [limit,report,Record.cost]
  | find side =>
    have bnd : MuxFind.X86_64.TerminationClaim := MuxFind.X86_64.equal.termination
    have l := (bnd _ _ _ _ h.2.2.2.2.1).choose_spec.2.1
    exact Nat.le_trans l (Nat.add_le_add_left (by decide : 10 ≤ 12) _)
  | create =>
    have l := StreamNew.X86_64.bound h.2.2.2.2.1
    simp only [report,Record.cost,List.length_map,limit]
    exact l
  | reset =>
    simp only [report,Record.cost,MuxRst.X86_64.callTrace,List.length_map,limit,MuxRst.X86_64.path]
    split <;> decide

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
    ((route q).map (limit q)).sum ≤ 1450 + 26*q.chain.length + 11*q.stream.table.heads.length := by
  simp only [route,incoming,ordinary,uniqueSyn,admitted,opened,rejected,queued,finish]
  repeat' first | split | (simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,limit,
    firstPath,branchPath,checkPath,otherPath,resumeOtherPath,duplicatePath,parityPath,backlogPath,makePath,testNewPath,ackPath,resetPath,resumeResetPath,rejectPath,exitPath,List.length_cons,List.length_nil]; omega)

end Libp2p.YamuxStream.X86_64
