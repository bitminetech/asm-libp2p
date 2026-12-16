import Proofs.GSSendPruneX86_64Backoff
import Proofs.GSSendPruneX86_64Queue
namespace Libp2p.GSSendPrune.X86_64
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
    (h : Ready s t (b+125) (allocated b s q) q) :
    ∃ u, Segment r b t (fillPhase b s q) u ∧ Args s u (b-1760) (b+334) (offered b s q) := by
  obtain ⟨a,outer,k,innerRange,dest,tag,delay⟩ := ranges s.regs.rdi q
  obtain ⟨_,p0,h0⟩ := startValue e res nz h
  have st0 : Partial b s q (Mem.write (allocated b s q) (origin s q) 34) :=
    byteStable (unchanged _ _) a 34
  obtain ⟨_,_,p1,h1⟩ := outerEmit e (encoding (inner q)) h0
    (st0.full e res nz) (allWritable e nz outer)
  have st1 : Partial b s q (emit Mem.write (origin s q+1)
      (Mem.write (allocated b s q) (origin s q) 34) (code (inner q))) :=
    GSRpc.X86_64.emitStable _ st0 outer
  obtain ⟨_,p2,h2⟩ := writeKeyRun e res nz h1 st1 k
  have st2 : Partial b s q _ := byteStable st1 (a:=keyAt s q) k 10
  obtain ⟨_,_,p3,h3⟩ := innerEmit e (encoding (count q)) h2
    (st2.full e res nz) (allWritable e nz innerRange)
  have st3 : Partial b s q _ := GSRpc.X86_64.emitStable (x:=keyAt s q+1) (code (count q)) st2 innerRange
  obtain ⟨_,p4,h4⟩ := beginCopy e res nz h3 st3
  obtain ⟨u,j,p5,h5⟩ := copyRun e res nz (xs:=q.name) h4 st3 e.valid.limit dest
    (fun i hi => ⟨e.nameRead i hi,fun _ lt => lt.contents e nz i hi⟩)
  have st4 : Partial b s q _ := GSRpc.X86_64.emitStable (x:=nameAt s q) q.name st3 dest
  obtain ⟨_,p6,h6⟩ := writeBackoffRun e res nz h5 st4 tag
  have st5 : Partial b s q _ := byteStable st4 (a:=backoffAt s q) tag 24
  obtain ⟨u,v,p7,h7⟩ := backoffEmit e (encoding q.seconds) h6
    (st5.full e res nz) (allWritable e nz delay)
  have done : Writing s u (b+321) (backoffAt s q+1+word (code q.seconds).length) v (bytes b s q) := by
    rw [bytes,wire,emit,emit_append,emit,emit_append,emit_append,emit]
    exact h7
  obtain ⟨v,p8,h8⟩ := queueRun e res nz done
  exact ⟨v,(((((((p0.append p1).append p2).append p3).append p4).append p5).append p6).append p7).append p8,h8⟩

end Libp2p.GSSendPrune.X86_64
