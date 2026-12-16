import Proofs.GSSendPruneARM64Backoff
import Proofs.GSSendPruneARM64Queue
namespace Libp2p.GSSendPrune.ARM64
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
    (h : Ready s t (b+116) (allocated b s q) q) :
    ∃ u, Segment b t (fillPhase b s q) u ∧ Args s u (b-1840) (b+348) (offered b s q) := by
  obtain ⟨a,outer,k,innerRange,dest,tag,delay⟩ := ranges (ptr s) q
  obtain ⟨_,p0,h0⟩ := startValue e res nz h
  have st0 : Partial b s q (Memory.write8 (allocated b s q) (origin s q) 34) :=
    byteStable (unchanged _ _) a 34
  obtain ⟨_,_,p1,h1⟩ := outerEmit e (encoding (inner q)) h0
    (st0.full e res nz) (allWritable e nz outer)
  have st1 : Partial b s q (emit Memory.write8 (origin s q+1)
      (Memory.write8 (allocated b s q) (origin s q) 34) (code (inner q))) :=
    GSRpc.ARM64.emitStable _ st0 outer
  obtain ⟨_,p2,h2⟩ := writeKeyRun e res nz h1 st1 k
  have st2 : Partial b s q _ := byteStable st1 (a:=keyAt s q) k 10
  obtain ⟨_,_,p3,h3⟩ := innerEmit e (encoding (count q)) h2
    (st2.full e res nz) (allWritable e nz innerRange)
  have st3 : Partial b s q _ := GSRpc.ARM64.emitStable (x:=keyAt s q+1) (code (count q)) st2 innerRange
  obtain ⟨_,p4,h4⟩ := beginCopy e res nz h3 st3
  obtain ⟨u,j,p5,h5⟩ := copyRun e res nz (xs:=q.name) h4 st3 e.valid.limit dest
    (fun i hi => ⟨e.nameRead i hi,fun _ lt => lt.contents e nz i hi⟩)
  have st4 : Partial b s q _ := GSRpc.ARM64.emitStable (x:=nameAt s q) q.name st3 dest
  obtain ⟨_,p6,h6⟩ := writeBackoffRun e res nz h5 st4 tag
  have st5 : Partial b s q _ := byteStable st4 (a:=backoffAt s q) tag 24
  obtain ⟨u,v,p7,h7⟩ := backoffEmit e (encoding q.seconds) h6
    (st5.full e res nz) (allWritable e nz delay)
  have done : Writing s u (b+332) (backoffAt s q+1+word (code q.seconds).length) v (bytes b s q) := by
    rw [bytes,wire,emit,emit_append,emit,emit_append,emit_append,emit]
    exact h7
  obtain ⟨v,p8,h8⟩ := queueRun e res nz done
  exact ⟨v,(((((((p0.append p1).append p2).append p3).append p4).append p5).append p6).append p7).append p8,h8⟩

end Libp2p.GSSendPrune.ARM64
