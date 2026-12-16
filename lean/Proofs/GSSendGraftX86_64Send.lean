import Proofs.GSSendGraftX86_64Queue
namespace Libp2p.GSSendGraft.X86_64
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
    (h : Ready s t (b+104) (allocated b s q) q) :
    ∃ u, Segment r b t (fillPhase b s q) u ∧ Args s u (b-1280) (b+266) (offered b s q) := by
  obtain ⟨a,outer,k,innerRange,dest⟩ := ranges s.regs.rdi q
  obtain ⟨_,p0,h0⟩ := startValue e res nz h
  have st0 : Partial b s q (Mem.write (allocated b s q) (origin s q) 26) :=
    byteStable (unchanged _ _) a 26
  obtain ⟨_,_,p1,h1⟩ := outerEmit e (encoding (inner q)) h0
    (st0.full e res nz) (allWritable e nz outer)
  have st1 : Partial b s q (emit Mem.write (origin s q+1)
      (Mem.write (allocated b s q) (origin s q) 26) (code (inner q))) :=
    GSRpc.X86_64.emitStable _ st0 outer
  obtain ⟨_,p2,h2⟩ := writeKeyRun e res nz h1 st1 k
  have st2 : Partial b s q _ := byteStable st1 (a:=keyAt s q) k 10
  obtain ⟨_,_,p3,h3⟩ := innerEmit e (encoding (count q)) h2
    (st2.full e res nz) (allWritable e nz innerRange)
  have st3 : Partial b s q _ := GSRpc.X86_64.emitStable (x:=keyAt s q+1) (code (count q)) st2 innerRange
  obtain ⟨_,p4,h4⟩ := beginCopy e res nz h3 st3
  obtain ⟨u,j,d,p5,h5⟩ := copyRun e res nz (xs:=q.name) h4 st3 e.valid.limit dest
    (fun i hi => ⟨e.nameRead i hi,fun _ lt => lt.contents e nz i hi⟩)
  have endCopy : Copying s u (b+253) j d 0 (bytes b s q) := by
    rw [bytes,wire,emit,emit_append,emit,emit_append]
    exact h5
  obtain ⟨v,p6,h6⟩ := queueRun e res nz endCopy
  exact ⟨v,(((((p0.append p1).append p2).append p3).append p4).append p5).append p6,h6⟩

end Libp2p.GSSendGraft.X86_64
