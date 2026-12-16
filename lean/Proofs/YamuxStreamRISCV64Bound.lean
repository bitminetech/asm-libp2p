import Proofs.YamuxStreamRISCV64Safety
import Proofs.YamuxStreamRISCV64Verify
noncomputable section
namespace Libp2p.YamuxStream.RISCV64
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





theorem pieceUnique {k : Block} {x : Machine}
    (h : Piece c p x t k) (g : Piece c p x u k) : t = u := by
  cases k with
  | code => exact segment_unique h g rfl
  | find =>
    have bnd : MuxFind.RISCV64.TerminationClaim := MuxFind.RISCV64.equal.termination
    obtain ⟨_,_,_,det,_⟩ := bnd _ _ _ _ _ _ _ _ h.1
    exact (det _ _ h.2).1.trans (det _ _ g.2).1.symm
  | create => exact StreamNew.RISCV64.unique h.2 g.2
  | reset =>
    have bnd : MuxRst.RISCV64.TerminationClaim := MuxRst.RISCV64.equal.termination
    obtain ⟨_,_,_,det⟩ := bnd _ _ _ h.1
    exact (det _ _ h.2).1.trans (det _ _ g.2).1.symm

theorem chainUnique {ks : List Block} {x : Machine}
    (h : Chain c p x t ks) (g : Chain c p x u ks) : t = u := by
  induction ks generalizing x with
  | nil => exact Eq.trans (Eq.symm h) g
  | cons k ks ih =>
    obtain ⟨v,a,l⟩ := h
    obtain ⟨w,a',d⟩ := g
    cases pieceUnique a a'
    exact ih l d

def limit (c : Call) : Block → Nat
  | .code path => path.length
  | .find _ _ => 11*c.q.chain.length + 11
  | .create => 1350 + 11*c.q.stream.table.heads.length
  | .reset => 12

theorem pieceCost {k : Block} (h : Piece c p t u k) :
    (report c k).cost ≤ limit c k := by
  cases k with
  | code => exact Nat.le_refl _
  | find =>
    have bnd : MuxFind.RISCV64.TerminationClaim := MuxFind.RISCV64.equal.termination
    exact (bnd _ _ _ _ _ _ _ _ h.1).choose_spec.2.1
  | create => exact StreamNew.RISCV64.bound h.1 h.2
  | reset =>
    simp only [report,Record.cost,MuxRst.RISCV64.trace,List.length_map,limit,MuxRst.RISCV64.path]
    split <;> decide

theorem chainCost {ks : List Block} (h : Chain c p t u ks) :
    (ks.map (fun k => (report c k).cost)).sum ≤ (ks.map (limit c)).sum := by
  induction ks generalizing t with
  | nil => exact Nat.le_refl _
  | cons k ks ih =>
    obtain ⟨x,a,l⟩ := h
    simp only [List.map_cons,List.sum_cons]
    exact Nat.add_le_add (pieceCost a) (ih l)

theorem bound (run : Run c p s t) :
    cost c ≤ 1450 + 26*c.q.chain.length + 11*c.q.stream.table.heads.length := by
  apply Nat.le_trans (chainCost run)
  simp only [route,incoming,ordinary,uniqueSyn,admitted,opened,rejected,queued,finish]
  repeat' first | split | (simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,limit,
    firstPath,branchPath,checkPath,otherPath,resumeOtherPath,duplicatePath,parityPath,backlogPath,makePath,testNewPath,ackPath,resetPath,resumeResetPath,rejectPath,exitPath,List.length_cons,List.length_nil]; omega)

end Libp2p.YamuxStream.RISCV64
