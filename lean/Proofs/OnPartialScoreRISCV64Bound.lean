import Proofs.OnPartialScoreRISCV64Safety
import Proofs.OnPartialScoreRISCV64Complete
noncomputable section
namespace Libp2p.OnPartialScore.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}


open SeenFind (AtByte)

private theorem fetch_injective {x y : Encoding} (same : Encoding.fetchResult x = Encoding.fetchResult y) :
    x = y := by
  cases x <;> cases y <;> simp_all [Encoding.fetchResult]

theorem segment_unique {base stop : Address} {s t u : Machine} {xs ys : List Observation}
    (h : Segment base stop s xs t) (g : Segment base stop s ys u) (len : xs.length = ys.length) : t = u := by
  induction h generalizing u ys with
  | done => cases g <;> simp_all
  | next site beforeReturn member pc fetched decoded retired tail ih =>
    cases g with
    | done => simp at len
    | next alternate _ _ _ fetched' decoded' retired' tail' =>
      have sameEncoding : site.encoding = alternate.encoding := by
        apply fetch_injective
        exact (EStateM.Result.ok.inj (fetched.symm.trans fetched')).1
      rw [sameEncoding] at decoded retired
      have sameInstr := (EStateM.Result.ok.inj (decoded.symm.trans decoded')).1
      rw [sameInstr] at retired
      have sameState := (EStateM.Result.ok.inj (retired.symm.trans retired')).2
      cases sameState
      exact ih tail' (Nat.succ.inj len)






theorem pieceUnique {k : Block} {x : Machine} {a b : Record}
    (h : Piece c p x t k a) (g : Piece c p x u k b) : t = u ∧ a = b := by
  cases k with
  | code => exact ⟨segment_unique h.1 g.1 rfl,h.2.trans g.2.symm⟩
  | find =>
    have term : TopicFind.RISCV64.TerminationClaim := TopicFind.RISCV64.equal.termination
    obtain ⟨_,_,_,det,_⟩ := term _ _ _ _ _ _ _ _ h.1
    exact ⟨(det _ _ h.2.1).1.trans (det _ _ g.2.1).1.symm,h.2.2.trans g.2.2.symm⟩
  | deliver =>
    obtain ⟨_,_,_,_,_,_,r,rfl⟩ := h
    obtain ⟨_,_,_,_,_,_,f,rfl⟩ := g
    obtain ⟨rfl,rfl,rfl⟩ := ScoreDelivery.RISCV64.unique r f
    exact ⟨rfl,rfl⟩
  | invalid =>
    obtain ⟨_,_,_,_,_,r,rfl⟩ := h
    obtain ⟨_,_,_,_,_,f,rfl⟩ := g
    obtain ⟨rfl,rfl⟩ := ScoreInvalid.RISCV64.unique r f
    exact ⟨rfl,rfl⟩

theorem chainUnique {ks : List Block} {x : Machine} {a b : List Record}
    (h : Chain c p x t ks a) (g : Chain c p x u ks b) : t = u ∧ a = b := by
  induction ks generalizing x a b with
  | nil => exact ⟨h.1.symm.trans g.1,h.2.trans g.2.symm⟩
  | cons k ks ih =>
    obtain ⟨v,_,_,p,rfl,l⟩ := h
    obtain ⟨w,_,_,q,rfl,r⟩ := g
    obtain ⟨rfl,rfl⟩ := pieceUnique p q
    obtain ⟨rfl,rfl⟩ := ih l r
    exact ⟨rfl,rfl⟩

def limit (c : Call) : Block → Nat
  | .code path => path.length
  | .find => (8 * c.q.key.count + 11) * c.q.key.entries.length + 15
  | .deliver => 1328
  | .invalid => 641

theorem pieceCost {k : Block} {o : Record} (h : Piece c p t u k o) : o.cost ≤ limit c k := by
  cases k with
  | code =>
    rw [h.2]
    exact Nat.le_refl _
  | find =>
    have term : TopicFind.RISCV64.TerminationClaim := TopicFind.RISCV64.equal.termination
    rw [h.2.2]
    exact (term _ _ _ _ _ _ _ _ h.1).choose_spec.2.1
  | deliver =>
    obtain ⟨_,_,_,entry,xs,ys,run,rfl⟩ := h
    have term : ScoreDelivery.RISCV64.TerminationClaim := ScoreDelivery.RISCV64.equal.termination
    obtain ⟨_,_,_,_,n,_,det⟩ := term _ _ _ entry
    obtain ⟨rfl,rfl,_⟩ := det _ _ _ run
    exact n
  | invalid =>
    obtain ⟨_,_,_,entry,xs,run,rfl⟩ := h
    have term : ScoreInvalid.RISCV64.TerminationClaim := ScoreInvalid.RISCV64.equal.termination
    obtain ⟨_,_,_,n,_,det⟩ := term _ _ _ entry
    obtain ⟨rfl,_⟩ := det _ _ run
    exact n

theorem chainCost {ks : List Block} {rs : List Record} (h : Chain c p t u ks rs) :
    (rs.map Record.cost).sum ≤ (ks.map (limit c)).sum := by
  induction ks generalizing t rs with
  | nil => rw [h.2]; exact Nat.le_refl _
  | cons k ks ih =>
    obtain ⟨_,_,_,piece,rfl,r⟩ := h
    simp only [List.map_cons,List.sum_cons]
    exact Nat.add_le_add (pieceCost piece) (ih r)

theorem routeLimit (c : Call) :
    ((route c).map (limit c)).sum ≤ 1368 + (8 * c.q.key.count + 11) * c.q.key.entries.length + 15 := by
  simp only [route,checked,searched,scored,finish]
  repeat' first | split | (simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,limit,
    startPath,checkPath,findPath,inspectPath,preparePath,deliverPath,invalidPath,resumePath,exitPath,
    List.length_cons,List.length_nil]; omega)

end Libp2p.OnPartialScore.RISCV64
