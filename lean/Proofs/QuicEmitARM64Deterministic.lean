import Proofs.QResetARM64Equal
import Proofs.StreamHandleARM64Equal
import Proofs.QEventARM64Equal
import Proofs.ChunkTakeARM64Equal
import Proofs.QRoom
import Proofs.QuicEmitCompose
import Proofs.QuicEmitARM64Segments
import Models.QuicEmitARM64Calls
namespace Libp2p.QuicEmit.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)

attribute [local instance] stream_handlePlacement


set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

theorem qEventUnique {b : Program} {s t u : State}
    {xs ys : List QEvent.ARM64.Access}
    (h : QEvent.ARM64.Retires b xs s t) (g : QEvent.ARM64.Retires b ys s u)
    (len : xs.length = ys.length) : t = u := by
  induction h generalizing u ys with
  | done => cases g <;> simp_all
  | next observed tail ih =>
    cases g with
    | done => simp at len
    | next other rest =>
      cases observed with
      | exec _ fetch _ _ =>
        cases other with
        | exec _ found _ _ =>
          have same := Option.some.inj (fetch.symm.trans found)
          rw [← same] at rest
          exact ih rest (Nat.succ.inj len)

theorem shellRoomUnique {b : Program} {s t u : State}
    {xs ys : List ShellRoom.ARM64.Access}
    (h : ShellRoom.ARM64.Retires b xs s t) (g : ShellRoom.ARM64.Retires b ys s u)
    (len : xs.length = ys.length) : t = u := by
  induction h generalizing u ys with
  | done => cases g <;> simp_all
  | next observed tail ih =>
    cases g with
    | done => simp at len
    | next other rest =>
      cases observed with
      | exec _ fetch _ _ =>
        cases other with
        | exec _ found _ _ =>
          have same := Option.some.inj (fetch.symm.trans found)
          rw [← same] at rest
          exact ih rest (Nat.succ.inj len)

theorem childUnique {v : Invocation} {s t u : State}
    (a : Child v s t) (d : Child v s u) : t = u := by
  obtain ⟨_,entry,run⟩ := a
  obtain ⟨_,_,other⟩ := d
  unfold Loaded at entry
  unfold CallRun at run other
  cases eq : v.job <;> rw [eq] at entry run other
  · obtain ⟨t₀,_,_,_,only⟩ := QReset.ARM64.equal.termination _ _ _ entry
    exact (only _ run).trans (only _ other).symm
  · exact qEventUnique run other rfl
  · obtain ⟨t₀,_,_,_,only⟩ := StreamHandle.ARM64.equal.termination _ _ _ _ entry
    exact (only _ run).trans (only _ other).symm
  · exact shellRoomUnique run other rfl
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

end Libp2p.QuicEmit.ARM64
