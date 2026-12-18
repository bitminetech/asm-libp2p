import Proofs.YamuxHeaderARM64Equal
import Proofs.ChunkTakeARM64Equal
import Proofs.YamuxEmitCompose
import Proofs.YamuxEmitARM64Segments
import Models.YamuxEmitARM64Calls
namespace Libp2p.YamuxEmit.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)


set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

theorem childUnique {v : Invocation} {s t u : State}
    (a : Child v s t) (d : Child v s u) : t = u := by
  obtain ⟨_,entry,run⟩ := a
  obtain ⟨_,_,other⟩ := d
  unfold Loaded at entry
  unfold CallRun at run other
  cases eq : v.job <;> rw [eq] at entry run other
  · obtain ⟨_,_,_,only,_⟩ := YamuxHeader.ARM64.equal.termination _ _ entry
    exact (only _ (YamuxHeader.ARM64.ObservedRetires.toStepsN run)).trans
      (only _ (YamuxHeader.ARM64.ObservedRetires.toStepsN other)).symm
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

end Libp2p.YamuxEmit.ARM64
