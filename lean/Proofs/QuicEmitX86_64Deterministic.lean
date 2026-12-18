import Proofs.QResetX86_64Equal
import Proofs.StreamHandleX86_64Equal
import Proofs.QEventX86_64Equal
import Proofs.ChunkTakeX86_64Equal
import Proofs.QRoom
import Proofs.QuicEmitCompose
import Proofs.QuicEmitX86_64Segments
import Models.QuicEmitX86_64Calls
namespace Libp2p.QuicEmit.X86_64
open X86
open VarintPut.X86_64 (Region Observation)
open PeerRelease.X86_64 (Rights)

attribute [local instance] stream_handlePlacement
attribute [local instance] qresetPlacement


set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

theorem qEventUnique {b : Val} {s t u : Cpu}
    {xs ys : List QEvent.X86_64.Event}
    (h : QEvent.X86_64.Retires b xs s t) (g : QEvent.X86_64.Retires b ys s u)
    (len : xs.length = ys.length) : t = u := by
  induction h generalizing u ys with
  | done => cases g <;> simp_all
  | next observed tail ih =>
    cases g with
    | done => simp at len
    | next other rest =>
      cases observed with
      | exec _ _ fetch =>
        cases other with
        | exec _ _ found =>
          have same := Option.some.inj (fetch.symm.trans found)
          rw [← same] at rest
          exact ih rest (Nat.succ.inj len)

theorem shellRoomUnique {b : Val} {s t u : Cpu}
    {xs ys : List ShellRoom.X86_64.Event}
    (h : ShellRoom.X86_64.Retires b xs s t) (g : ShellRoom.X86_64.Retires b ys s u)
    (len : xs.length = ys.length) : t = u := by
  induction h generalizing u ys with
  | done => cases g <;> simp_all
  | next observed tail ih =>
    cases g with
    | done => simp at len
    | next other rest =>
      cases observed with
      | exec _ _ fetch =>
        cases other with
        | exec _ _ found =>
          have same := Option.some.inj (fetch.symm.trans found)
          rw [← same] at rest
          exact ih rest (Nat.succ.inj len)

theorem childUnique {r : Rights} {v : Invocation} {s t u : Cpu}
    (a : Child r v s t) (d : Child r v s u) : t = u := by
  obtain ⟨_,entry,run⟩ := a
  obtain ⟨_,_,other⟩ := d
  unfold Loaded at entry
  unfold CallRun at run other
  cases eq : v.job <;> rw [eq] at entry run other
  · obtain ⟨t₀,_,_,_,only⟩ := QReset.X86_64.equal.termination _ _ _ entry
    exact (only _ run).trans (only _ other).symm
  · exact qEventUnique run other rfl
  · obtain ⟨t₀,_,_,_,only⟩ := StreamHandle.X86_64.equal.termination _ _ _ _ entry
    exact (only _ run).trans (only _ other).symm
  · exact shellRoomUnique run other rfl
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

end Libp2p.QuicEmit.X86_64
