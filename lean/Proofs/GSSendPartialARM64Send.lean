import Proofs.GSSendPartialARM64Parts
import Proofs.GSSendPartialARM64Queue
namespace Libp2p.GSSendPartial.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 1400000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}

open SeenFind (AtByte)

open GSRpc (code emit encoding emit_append)

theorem send (e : CallBoundary b s q) (res : Reserved b s q) (nz : place q ≠ 0)
    (h : Ready s t (b+96) (allocated b s q) q) :
    ∃ u, Segment b t (fillPhase b s q) u ∧ Args s u (b-44448) (b+232) (offered b s q) := by
  obtain ⟨_,p0,h0⟩ := beginWrite e res h
  obtain ⟨_,_,_,p1,h1⟩ := partsRun e res nz q.parts h0 (unchanged _ _) (startRoom e.valid _) e.fields.desc
    (fun _ h => h) (fun i hi => ⟨i,hi,rfl⟩)
  obtain ⟨u,p2,h2⟩ := queueRun e res nz h1
  exact ⟨u,(p0.append p1).append p2,h2⟩

end Libp2p.GSSendPartial.ARM64
