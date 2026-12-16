import Proofs.GSSendPartialPacking
import Proofs.GSSendPartialARM64Write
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



theorem partsRun (e : CallBoundary b s q) (z : Reserved b s q) (nz : place q ≠ 0)
    {d x : Word} {m : Memory} (fs : List Part)
    (h : Loop d s t (b+108) x m)
    (lt : Partial b s q m)
    (room : Room (arg s) d fs.length) (desc : Descriptors s.mem.read64 d fs)
    (sub : ∀ f ∈ fs, f ∈ q.parts)
    (out : Offsets (ptr s) q x (pack fs).length) :
    ∃ u d' y, Segment b t (emitParts b (eventPtr s) d x fs) u ∧
      Loop d' s u (b+212) y (emit Memory.write8 x m (pack fs)) := by
  induction fs generalizing d x m t with
  | nil =>
    obtain ⟨u,path,g⟩ := writeStop e z nz h lt room desc
    exact ⟨u,d,x,path,g⟩
  | cons f fs ih =>
    obtain ⟨key,len,start,ds⟩ := desc
    have inside := sub f (by simp)
    rw [pack_cons,List.length_append] at out
    obtain ⟨here,remaining⟩ := out.split
    obtain ⟨dst,prefixRange,data⟩ := destinations (f:=f) here
    obtain ⟨_,p0,h0⟩ := writeStart e z nz h lt room key len dst
    have st0 : Partial b s q _ := byteStable lt dst (f.tag.truncate 8)
    obtain ⟨_,_,p1,h1⟩ := outerEmit e (encoding f.size) h0
      (st0.full e z nz) (allWritable e nz prefixRange)
    have st1 : Partial b s q _ := GSRpc.ARM64.emitStable (x:=x+1) (code f.size) st0 prefixRange
    obtain ⟨_,p2,h2⟩ := prepareRun e z nz h1 st1 room start len
    obtain ⟨_,_, p3,h3⟩ := copyRun e z nz (xs:=f.bytes) h2 st1 (e.valid.limit f inside) data
      (fun i hi => ⟨e.dataRead f inside i hi,fun _ l => contentRead e z nz l f inside i hi⟩)
    have st2 : Partial b s q _ :=
      GSRpc.ARM64.emitStable (x:=x+1+word (code f.size).length) f.bytes st1 data
    obtain ⟨_,p4,h4⟩ := nextPart e z nz h3 st2
    rw [endOffset] at h4
    obtain ⟨u,d',y,p5,h5⟩ := ih h4 st2 room.next ds (fun g hg => sub g (List.mem_cons_of_mem _ hg)) remaining
    rw [emitParts,pack_cons,emit_append,partEmit]
    exact ⟨u,d',y,((((p0.append p1).append p2).append p3).append p4).append p5,h5⟩

end Libp2p.GSSendPartial.ARM64
