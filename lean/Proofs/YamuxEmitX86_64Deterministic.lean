import Proofs.YamuxHeaderX86_64Equal
import Proofs.ChunkTakeX86_64Equal
import Proofs.YamuxEmitCompose
import Proofs.YamuxEmitX86_64Segments
import Models.YamuxEmitX86_64Calls
namespace Libp2p.YamuxEmit.X86_64
open X86
open VarintPut.X86_64 (Region Observation)
open PeerRelease.X86_64 (Rights)


set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

theorem childUnique {r : Rights} {v : Invocation} {s t u : Cpu}
    (a : Child r v s t) (d : Child r v s u) : t = u := by
  obtain ⟨_,entry,run⟩ := a
  obtain ⟨_,_,other⟩ := d
  unfold Loaded at entry
  unfold CallRun at run other
  cases eq : v.job <;> rw [eq] at entry run other
  · obtain ⟨_,_,_,only,_⟩ := YamuxHeader.X86_64.equal.termination _ _ _ entry
    exact (only _ run.1).trans (only _ other.1).symm
  · obtain ⟨t₀,_,_,_,only⟩ := ChunkTake.X86_64.equal.termination _ _ _ _ entry
    exact (only _ run).trans (only _ other).symm

theorem pieceUnique {r : Rights} {b stack : Word} {a : Addresses} {q : Request}
    (e : Edge) (s t u : Cpu) (h : Piece r b stack a q e s t)
    (k : Piece r b stack a q e s u) : t = u := by
  obtain ⟨x,before,after⟩ := h
  obtain ⟨y,prior,post⟩ := k
  cases segment_unique before prior rfl
  cases h : e.job q <;> rw [h] at after post
  · exact Eq.trans (Eq.symm after) post
  · exact childUnique after post

theorem pathUnique {r : Rights} {b stack : Word} {a : Addresses} {q : Request} {es : List Edge}
    {s t u : Cpu} (h : Chain (Piece r b stack a q) s t es)
    (k : Chain (Piece r b stack a q) s u es) : t = u :=
  deterministic h k fun e _ => pieceUnique e

end Libp2p.YamuxEmit.X86_64
