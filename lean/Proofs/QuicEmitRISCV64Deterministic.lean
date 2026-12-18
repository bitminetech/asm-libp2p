import Proofs.QResetRISCV64Equal
import Proofs.StreamHandleRISCV64Equal
import Proofs.QEventRISCV64Equal
import Proofs.ChunkTakeRISCV64Equal
import Proofs.QRoom
import Proofs.QuicEmitCompose
import Models.QuicEmitRISCV64Calls
noncomputable section
namespace Libp2p.QuicEmit.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchByte patchWord)

attribute [local instance] stream_handlePlacement
attribute [local instance] qresetPlacement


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


theorem childUnique {p : Mapping} {v : Invocation} {s t u : Machine}
    (a : Child p v s t) (d : Child p v s u) : t = u := by
  obtain ⟨_,entry,run⟩ := a
  obtain ⟨_,_,other⟩ := d
  unfold Loaded at entry
  unfold CallRun at run other
  cases eq : v.job <;> rw [eq] at entry run other
  · obtain ⟨t₀,_,_,_,only⟩ := QReset.RISCV64.equal.termination _ _ _ entry
    exact (only _ run).trans (only _ other).symm
  · obtain ⟨t₀,_,_,only⟩ := QEvent.RISCV64.equal.termination _ _ _ entry
    exact (only _ _ run).1.trans (only _ _ other).1.symm
  · obtain ⟨t₀,_,_,only⟩ := StreamHandle.RISCV64.equal.termination _ _ _ entry
    exact (only _ run).trans (only _ other).symm
  · obtain ⟨t₀,_,_,_,only⟩ := ShellRoom.RISCV64.equal.termination _ _ _ _ _ _ entry.1
    exact (only _ _ run).1.trans (only _ _ other).1.symm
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

end Libp2p.QuicEmit.RISCV64
