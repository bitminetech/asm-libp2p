import Proofs.GSSendMsgARM64DataRun
import Proofs.GSSendMsgARM64Queue
namespace Libp2p.GSSendMsg.ARM64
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
    ∃ u, Segment b t (fillPhase b s q) u ∧ Args s u (b-976) (b+316) (offered b s q) := by
  obtain ⟨a,outer,data,k,innerRange,dest⟩ := ranges (ptr s) q
  obtain ⟨_,p0,h0⟩ := startValue e res nz h
  have st0 : Partial b s q (Memory.write8 (allocated b s q) (origin s q) 18) :=
    byteStable (unchanged _ _) a 18
  obtain ⟨_,_,p1,h1⟩ := outerEmit e (encoding (inner q)) h0
    (st0.full e res nz) (allWritable e nz outer)
  have st1 : Partial b s q (emit Memory.write8 (origin s q+1)
      (Memory.write8 (allocated b s q) (origin s q) 18) (code (inner q))) :=
    GSRpc.ARM64.emitStable _ st0 outer
  obtain ⟨_,pa,ha⟩ := beginData e res nz h1 st1
  obtain ⟨_,j0,pb,hb⟩ := dataRun e res nz (xs:=q.content) ha st1 e.valid.dataLimit data
    (fun i hi => ⟨e.dataRead i hi,fun _ lt => lt.dataContents e nz i hi⟩)
  have stData := GSRpc.ARM64.emitStable (x:=dataAt s q) q.content st1 data
  obtain ⟨_,p2,h2⟩ := writeKeyRun e res nz (p:=keyAt s q) (w:=j0)
    ⟨hb.1,hb.2.1,hb.2.2.1⟩ stData k
  have st2 : Partial b s q _ := byteStable stData (a:=keyAt s q) k 34
  obtain ⟨_,_,p3,h3⟩ := innerEmit e (encoding (count q)) h2
    (st2.full e res nz) (allWritable e nz innerRange)
  have st3 : Partial b s q _ := GSRpc.ARM64.emitStable (x:=keyAt s q+1) (code (count q)) st2 innerRange
  obtain ⟨_,p4,h4⟩ := beginCopy e res nz h3 st3
  obtain ⟨u,j,d,p5,h5⟩ := copyRun e res nz (xs:=q.name) h4 st3 e.valid.limit dest
    (fun i hi => ⟨e.nameRead i hi,fun _ lt => lt.contents e nz i hi⟩)
  have endCopy : Copying s u (b+300) j d 0 (bytes b s q) := by
    rw [bytes,wire,emit,emit_append,emit_append,emit,emit_append]
    exact h5
  obtain ⟨v,p6,h6⟩ := queueRun e res nz endCopy
  exact ⟨v,(((((((p0.append p1).append pa).append pb).append p2).append p3).append p4).append p5).append p6,h6⟩

end Libp2p.GSSendMsg.ARM64
