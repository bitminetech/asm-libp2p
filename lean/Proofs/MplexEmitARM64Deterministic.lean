import Proofs.MplexHeaderARM64Equal
import Proofs.ChunkTakeARM64Equal
import Proofs.MplexEmitCompose
import Models.MplexEmitARM64Calls
namespace Libp2p.MplexEmit.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)


set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

attribute [local instance] placement

theorem segment_unique {b : Word} {s t u : State} {xs ys : List Observation}
    (h : Segment b s xs t) (g : Segment b s ys u) (len : xs.length = ys.length) : t = u := by
  induction h generalizing u ys with
  | stop => cases g <;> simp_all
  | step i pc live fetch grant rest ih =>
    cases g with
    | stop => simp at len
    | step j _ _ fetch' _ rest' =>
      have same := Option.some.inj (fetch.symm.trans fetch')
      rw [← same] at rest'
      exact ih rest' (Nat.succ.inj len)


private theorem canonical {b : Word} {s t : State} {e : VarintPut.ARM64.Access}
    (h : MplexHeader.ARM64.Step b s e t) :
    ∃ i, (MplexHeader.ARM64.program b).fetchMem s.mem s.pc = some i ∧
      t = (MplexHeader.ARM64.program b).evalInst i s := by
  cases h with
  | wrapper step => exact ⟨_,step.1.2.2.1,step.1.2.2.2⟩
  | writer step =>
    cases step with
    | @exec i live fetched listed allowed =>
      refine ⟨i, ?_, ?_⟩
      · unfold Program.fetchMem at fetched ⊢
        simpa only [show (MplexHeader.ARM64.program b).externAt? s.pc = none from rfl,
          show (VarintPut.ARM64.program (MplexHeader.ARM64.writer b)).externAt? s.pc = none from rfl] using fetched
      · simp only [VarintPut.ARM64.instructions,List.mem_cons,List.not_mem_nil,or_false] at listed
        rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Program.evalInst,execInstWithSvc]

private theorem sameStep {b : Word} {s t u : State} {e : VarintPut.ARM64.Access}
    (h : MplexHeader.ARM64.Step b s e t) (g : MplexHeader.ARM64.Step b s e u) : t = u := by
  obtain ⟨i,a,rfl⟩ := canonical h
  obtain ⟨j,d,rfl⟩ := canonical g
  rw [Option.some.inj (a.symm.trans d)]

private theorem sameHeader {b : Word} {s t u : State} {xs : List VarintPut.ARM64.Access}
    (h : MplexHeader.ARM64.Retires b s xs t)
    (g : MplexHeader.ARM64.Retires b s xs u) : t = u := by
  induction h generalizing u with
  | done => cases g; rfl
  | cpu step _ ih =>
    cases g with
    | cpu other rest =>
      cases sameStep step other
      exact ih rest

theorem childUnique {v : Invocation} {s t u : State}
    (a : Child v s t) (d : Child v s u) : t = u := by
  obtain ⟨_,_,entry,run⟩ := a
  obtain ⟨_,_,_,other⟩ := d
  unfold Loaded at entry
  unfold CallRun at run other
  cases eq : v.job <;> rw [eq] at entry run other
  · exact sameHeader run other
  · obtain ⟨t₀,_,_,_,only⟩ := ChunkTake.ARM64.equal.termination _ _ _ entry
    exact (only _ run).trans (only _ other).symm

theorem pieceUnique {b stack : Word} {a : Addresses} {q : Request}
    (e : Edge) (s t u : State) (h : Piece b stack a q e s t)
    (k : Piece b stack a q e s u) : t = u := by
  obtain ⟨x,before,after⟩ := h
  obtain ⟨y,prior,post⟩ := k
  cases segment_unique before prior rfl
  cases h : e.job q <;> rw [h] at after post
  · exact Eq.trans (Eq.symm after) post
  · exact childUnique after post

theorem pathUnique {b stack : Word} {a : Addresses} {q : Request} {es : List Edge}
    {s t u : State} (h : Chain (Piece b stack a q) s t es)
    (k : Chain (Piece b stack a q) s u es) : t = u :=
  deterministic h k fun e _ => pieceUnique e

end Libp2p.MplexEmit.ARM64
