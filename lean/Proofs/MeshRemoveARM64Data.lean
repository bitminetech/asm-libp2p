import Proofs.MeshRemoveARM64Called
namespace Libp2p.MeshRemove.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}

open SeenFind (AtByte)


def scored (s : State) (q : Request) :=
  ScoreMeshLeave.applyUpdate .arm64 q.departure Memory.write64 (ptr s) (spills s)
def cleared (s : State) (q : Request) :=
  (scored s q).write64 (ptr s) (remaining q)

theorem stableScore (s : State) (q : Request) :
    Stable (Contains (failure s) 8) (spills s) (scored s q) := by
  unfold scored ScoreMeshLeave.applyUpdate
  split
  · exact changed (unchanged _ _) _ _ (fun _ h => h)
  · exact unchanged _ _

theorem stableClear (s : State) (q : Request) :
    Stable (Contains (ptr s) 64) (spills s) (cleared s q) :=
  changed (widen (stableScore s q) (fun _ h => subrange 40 (by decide) h))
    _ _ (fun _ h => cell0 h)

theorem phase1 (s : State) (q : Request) :
    Stable (edits s) (spills s) (scored s q) :=
  widen (stableScore s q) (fun _ => Or.inl)

theorem phase2 (s : State) (q : Request) :
    Stable (edits s) (spills s) (cleared s q) :=
  changed (phase1 s q) _ _ (fun _ h => .inr (.inl h))

theorem phase3 (s : State) (q : Request) :
    Stable (edits s) (spills s) (result s q) :=
  changed (phase2 s q) (count s) (q.mesh-1) (fun _ h => .inr (.inr h))

theorem full (h : Stable (edits s) (spills s) m) :
    Stable (owned s) s.mem m :=
  thenWrite (widen (spilled s) (fun _ => Or.inl)) (widen h (fun _ => Or.inr))

theorem memberRead (e : CallBoundary b s q) :
    (scored s q).read64 (ptr s) = q.departure.member := by
  refine Eq.trans (kept (stableScore s q) ?_) (Eq.trans (kept (spilled s) ?_) e.fields.fields.member)
  · intro a ha
    exact apart (p:=ptr s) (i:=0) (j:=40) (by decide) (by decide) (by decide)
      (by simpa [word] using ha)
  · exact fun a ha hl => separate e hl (.inr (.inl ha))

theorem countRead (e : CallBoundary b s q) :
    (cleared s q).read64 (count s) = q.mesh := by
  refine Eq.trans (kept (stableClear s q) e.disjoint)
    (Eq.trans (kept (spilled s) ?_) e.fields.count)
  exact fun a ha hl => separate e hl (.inr (.inr ha))

theorem pop0 (e : CallBoundary b s q) (st : Stable (edits s) (spills s) m) :
    m.read64 (frame s) = s.readReg64 .x29 := by
  refine Eq.trans (kept st (fun a h => separate e (stackBase h))) ?_
  unfold peek spills
  refine Eq.trans (freshWord (y:=frame s+24) _ ?_) ?_
  · intro a ha
    apply apart (p:=frame s) (i:=0) (j:=24) (by decide) (by decide) (by decide)
    simpa [word] using ha
  refine Eq.trans (freshWord (y:=frame s+16) _ ?_) ?_
  · intro a ha
    apply apart (p:=frame s) (i:=0) (j:=16) (by decide) (by decide) (by decide)
    simpa [word] using ha
  refine Eq.trans (freshWord (y:=frame s+8) _ ?_) ?_
  · intro a ha
    apply apart (p:=frame s) (i:=0) (j:=8) (by decide) (by decide) (by decide)
    simpa [word] using ha
  exact readWordWrite _ _ _

theorem pop1 (e : CallBoundary b s q) (st : Stable (edits s) (spills s) m) :
    m.read64 (frame s+8) = s.readReg64 .lr := by
  refine Eq.trans (kept st (fun a h => separate e (stackRange (j:=8) (by decide) h))) ?_
  unfold peek spills
  refine Eq.trans (freshWord (y:=frame s+24) _ ?_) ?_
  · intro a ha
    apply apart (p:=frame s) (i:=8) (j:=24) (by decide) (by decide) (by decide)
    simpa [word] using ha
  refine Eq.trans (freshWord (y:=frame s+16) _ ?_) ?_
  · intro a ha
    apply apart (p:=frame s) (i:=8) (j:=16) (by decide) (by decide) (by decide)
    simpa [word] using ha
  exact readWordWrite _ _ _

theorem pop2 (e : CallBoundary b s q) (st : Stable (edits s) (spills s) m) :
    m.read64 (frame s+16) = ptr s := by
  refine Eq.trans (kept st (fun a h => separate e (stackRange (j:=16) (by decide) h))) ?_
  unfold peek spills
  refine Eq.trans (freshWord (y:=frame s+24) _ ?_) ?_
  · intro a ha
    apply apart (p:=frame s) (i:=16) (j:=24) (by decide) (by decide) (by decide)
    simpa [word] using ha
  exact readWordWrite _ _ _

theorem pop3 (e : CallBoundary b s q) (st : Stable (edits s) (spills s) m) :
    m.read64 (frame s+24) = arg s := by
  refine Eq.trans (kept st (fun a h => separate e (stackRange (j:=24) (by decide) h))) ?_
  unfold peek spills
  exact readWordWrite _ _ _

end Libp2p.MeshRemove.ARM64
