import Proofs.OnAcceptedARM64Locate
import Proofs.OnAcceptedARM64Factor
import Proofs.OnAcceptedARM64Compute
import Proofs.OnAcceptedARM64Publish
import Proofs.OnAcceptedARM64Copy
namespace Libp2p.OnAccepted.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 5200000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}

open StreamReset.ARM64 (widen thenWrite Kept)



theorem sendAdopt (e : CallBoundary b s q) (d : Live s t (b+156)) (mem : t.mem = configured b s q)
    (h : Stable (Rest s q) (ins s) (configured b s q)) (fits : 32 ≤ room q)
    (r0 : t.readReg64 .x0 = ptr s) (r2 : t.readReg64 .x2 = out s) (r3 : t.readReg64 .x3 = offset q) (r4 : t.readReg64 .x4 = word q.count) (r5 : t.readReg64 .x5 = cursor (out s) q) (r7 : t.readReg64 .x7 = q.token) (gen : t.readReg64 .x9 = header q)
    (nz : offset q ≠ 0)
    (tab : Memory.read64 (configured b s q) (ptr s+1296) = word (OnAccepted.start q)) :
    ∃ u, Part b s q (adoptPath) t u ∧ Live s u (b+224) ∧ u.mem = adopt Memory.write64 (out s) q (configured b s q) := by
  obtain ⟨x,p,d1,m1,a2,a3,a4,a5,a7,a9⟩ := runLocate e d mem h r0 r2 r3 r4 r5 r7 gen tab
  obtain ⟨y,j,d2,m2,b2,b3,b4,b5,b7,b9,c⟩ := runFactor e d1 m1 h a2 a3 a4 a5 a7 a9
  obtain ⟨z,k,d3,m3,c2,c3,c4,c5,c7⟩ := runCompute e d2 m2 h b2 b3 b4 b5 b7 b9 c nz
  obtain ⟨u,l,rest⟩ := runPublish e d3 m3 h c2 c3 c4 c5 c7 fits
  refine ⟨u,?_,rest⟩
  unfold Part
  rw [show adoptPath = locatePath ++ factorPath ++ computePath ++ publishPath from rfl,
    List.map_append,List.map_append,List.map_append]
  exact Segment.append (Segment.append (Segment.append p j) k) l

end Libp2p.OnAccepted.ARM64
