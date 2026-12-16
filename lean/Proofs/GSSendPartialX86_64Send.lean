import Proofs.GSSendPartialX86_64Parts
import Proofs.GSSendPartialX86_64Queue
namespace Libp2p.GSSendPartial.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 1400000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}




open GSRpc (code emit encoding emit_append)

theorem send (e : Boundary r b s q) (res : Reserved b s q) (nz : place q ≠ 0)
    (h : Ready s t (b+103) (allocated b s q) q) :
    ∃ u, Segment r b t (fillPhase b s q) u ∧ Args s u (b-48192) (b+235) (offered b s q) := by
  obtain ⟨_,p0,h0⟩ := beginWrite e res h
  obtain ⟨_,_,_,p1,h1⟩ := partsRun e res nz q.parts h0 (unchanged _ _) (startRoom e.valid _) e.fields.desc
    (fun _ h => h) (fun i hi => ⟨i,hi,rfl⟩)
  obtain ⟨u,p2,h2⟩ := queueRun e res nz h1
  exact ⟨u,(p0.append p1).append p2,h2⟩

end Libp2p.GSSendPartial.X86_64
