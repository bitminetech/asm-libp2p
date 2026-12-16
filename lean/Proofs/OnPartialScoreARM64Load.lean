import Proofs.OnPartialScoreARM64Address
namespace Libp2p.OnPartialScore.ARM64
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


theorem loadHeader (e : CallBoundary b s q) (d : Live s t (b+52)) (mem : t.mem = saved s)
    (p : ptr t = ptr s) (src : arg t = arg s) (hh : t.readReg64 .x3 = q.handle)
    (ix : t.readReg64 .x4 = peer q) (arow : t.readReg64 .x5 = peerAddr (ptr s) q)
    (range : index q < q.peers.count) :
    ∃ u, Part b s q [13] t u ∧ Live s u (b+56) ∧ u.mem = saved s ∧ ptr u = ptr s ∧
      arg u = arg s ∧ u.readReg64 .x3 = q.handle ∧ u.readReg64 .x4 = peer q ∧
      u.readReg64 .x5 = q.header (row q) := by
  have im := localImage e (savedAll s)
  have value := headerValue e range
  have gr := (savedAll s).2.1 _ _ (e.peerRowR range)
  have slot : t.mem.canRead (r64 t .x5) 8 = true := by rw [mem,r64,arow]; exact gr
  have v : t.mem.read64 (r64 t .x5) = q.header (row q) := by rw [mem,r64,arow]; exact value
  have loc : Located b t [13] := by
    simp [Located,allowed,address,d.pc,mem,im,d.running,gr,arow,r64]
  have tr : trace b t [13] = [event b s q 13] := by
    simp [trace,event,word,accesses,instructions,PeerRelease.ARM64.accesses,evalAddrMode,
      MemWidth.bytes,d.pc,arow]
  refine ⟨scalar b t 13,?_,⟨?_,d.running,d.sp,d.fp,d.env,?_⟩,mem,p,src,hh,ix,?_⟩
  · unfold Part
    rw [List.map_cons,List.map_nil,← tr]
    exact loc.run
  · simp [scalar,address,State.setPC]
  · intro j h a b' c
    have ne : j ≠ 5#5 := by intro eq; subst j; revert h; decide
    simpa [scalar,address,State.setPC,State.readReg64,State.writeReg64,RegFile.read,RegFile.write,ne] using d.regs j h a b' c
  · simpa [scalar,address,r64,State.setPC,State.readReg64,State.writeReg64,RegFile.read,RegFile.write] using v

end Libp2p.OnPartialScore.ARM64
