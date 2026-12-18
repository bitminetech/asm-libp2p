import Proofs.MplexHeaderRISCV64Equal
import Proofs.ChunkTakeRISCV64Equal
import Proofs.MplexEmitCompose
import Models.MplexEmitRISCV64Calls
noncomputable section
namespace Libp2p.MplexEmit.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchByte patchWord)


set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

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

attribute [local instance] placement

private theorem sameStep {b : Word} {s t u : Machine} {e : MplexHeader.RISCV64.Event}
    (h : MplexHeader.RISCV64.Step b s e t) (g : MplexHeader.RISCV64.Step b s e u) : t = u := by
  cases h with
  | wrapper f =>
    generalize he : MplexHeader.RISCV64.Event.wrapper _ _ = e at g
    cases g with
    | wrapper k =>
      have same := (MplexHeader.RISCV64.Event.wrapper.inj he).2
      unfold MplexHeader.RISCV64.fetchedStep at f k
      dsimp only at f k
      rw [same] at f
      exact (EStateM.Result.ok.inj (f.2.2.2.symm.trans k.2.2.2)).2
    | writer _ => contradiction
  | writer f =>
    generalize he : MplexHeader.RISCV64.Event.writer _ _ = e at g
    cases g with
    | wrapper _ => contradiction
    | writer k =>
      have same := (MplexHeader.RISCV64.Event.writer.inj he).2
      cases same
      cases f with
      | next _ _ _ _ _ r1 t1 =>
        cases k with
        | next _ _ _ _ _ r2 t2 =>
          cases t1
          cases t2
          exact (EStateM.Result.ok.inj (r1.symm.trans r2)).2

private theorem sameHeader {p : Mapping} {b a d sp : Word} {s t u : Machine} {xs : MplexHeader.RISCV64.Trace}
    (h : MplexHeader.RISCV64.ClosedInvocation p b a d sp s xs t)
    (g : MplexHeader.RISCV64.ClosedInvocation p b a d sp s xs u) : t = u := by
  induction h generalizing u with
  | done => cases g; rfl
  | next step tail ih =>
    cases g with
    | next other rest =>
      have eq := sameStep (step [] (by simp [MplexHeader.RISCV64.SafeWrites]))
        (other [] (by simp [MplexHeader.RISCV64.SafeWrites]))
      change _ = _ at eq
      cases eq
      exact ih rest

theorem childUnique {p : Mapping} {v : Invocation} {s t u : Machine}
    (a : Child p v s t) (d : Child p v s u) : t = u := by
  obtain ⟨_,_,entry,run⟩ := a
  obtain ⟨_,_,_,other⟩ := d
  unfold Loaded at entry
  unfold CallRun at run other
  cases eq : v.job <;> rw [eq] at entry run other
  · exact sameHeader run.2 other.2
  · obtain ⟨t₀,_,_,_,only⟩ := ChunkTake.RISCV64.equal.termination _ _ _ entry
    exact (only _ run).trans (only _ other).symm

theorem pieceUnique {p : Mapping} {b stack stop : Word} {a : Addresses} {q : Request}
    (e : Edge) (s t u : Machine) (h : Piece p b stack a q stop e s t)
    (k : Piece p b stack a q stop e s u) : t = u := by
  obtain ⟨x,before,after⟩ := h
  obtain ⟨y,prior,post⟩ := k
  cases segment_unique before prior rfl
  cases h : e.job q <;> rw [h] at after post
  · exact Eq.trans (Eq.symm after) post
  · exact childUnique after post

theorem pathUnique {p : Mapping} {b stack stop : Word} {a : Addresses} {q : Request} {es : List Edge}
    {s t u : Machine} (h : Chain (Piece p b stack a q stop) s t es)
    (k : Chain (Piece p b stack a q stop) s u es) : t = u :=
  deterministic h k fun e _ => pieceUnique e

end Libp2p.MplexEmit.RISCV64
