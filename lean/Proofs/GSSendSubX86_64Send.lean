import Proofs.GSSendSubX86_64Want
import Proofs.GSSendSubX86_64Supply
import Proofs.GSSendSubX86_64Queue
namespace Libp2p.GSSendSub.X86_64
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
    (h : Ready s t (b+121) (allocated b s q) q) :
    ∃ u, Segment r b t (fillPhase b s q) u ∧ Args s u (b-368) (b+327) (offered b s q) := by
  obtain ⟨a,outer,k,innerRange,dest,extra⟩ := ranges s.regs.rdi q
  obtain ⟨_,p0,h0⟩ := startValue e res nz h
  have st0 : Partial b s q (Mem.write (allocated b s q) (origin s q) 8) :=
    byteStable (unchanged _ _) a 8
  obtain ⟨_,_,p1,h1⟩ := outerEmit e (encoding (inner q)) h0
    (st0.full e res nz) (allWritable e nz outer)
  have st1 : Partial b s q (emit Mem.write (origin s q+1)
      (Mem.write (allocated b s q) (origin s q) 8) (code (inner q))) :=
    GSRpc.X86_64.emitStable _ st0 outer
  obtain ⟨_,p2,h2⟩ := writeKeyRun e res nz h1 st1 k
  have st2 : Partial b s q _ := byteStable st1 (a:=keyAt s q) k 18
  obtain ⟨_,_,p3,h3⟩ := innerEmit e (encoding (count q)) h2
    (st2.full e res nz) (allWritable e nz innerRange)
  have st3 : Partial b s q _ := GSRpc.X86_64.emitStable (x:=keyAt s q+1) (code (count q)) st2 innerRange
  obtain ⟨_,p4,h4⟩ := beginCopy e res nz h3 st3
  obtain ⟨u,j,p5,h5⟩ := copyRun e res nz (xs:=q.name) h4 st3 e.valid.limit dest
    (fun i hi => ⟨e.nameRead i hi,fun _ lt => lt.contents e nz i hi⟩)
  have st4 := GSRpc.X86_64.emitStable (x:=nameAt s q) q.name st3 dest
  rw [extras,List.length_append] at extra
  obtain ⟨_,p6,h6⟩ := wantRun e res nz (p:=nameAt s q+word q.name.length)
    (w:=j) ⟨h5.1,h5.2.1,h5.2.2.1⟩ st4 extra.split.1
  have st5 := GSRpc.X86_64.emitStable (x:=nameAt s q+word q.name.length)
    (optionBytes 3 (wants q)) st4 extra.split.1
  obtain ⟨u7,p7,h7⟩ := sendRun e res nz h6 st5 extra.split.2
  have done : Writing s u7 (b+314)
      (nameAt s q+word q.name.length+word (optionBytes 3 (wants q)).length+word (optionBytes 4 (sends q)).length)
      (flag (sends q)) (bytes b s q) := by
    rw [bytes,wire,extras,emit,emit_append,emit,emit_append,emit_append,emit_append]
    exact h7
  obtain ⟨v,p8,h8⟩ := queueRun e res nz done
  refine ⟨v,?_,h8⟩
  simpa only [fillPhase,options,List.append_assoc] using
    (((((((p0.append p1).append p2).append p3).append p4).append p5).append p6).append p7).append p8

end Libp2p.GSSendSub.X86_64
