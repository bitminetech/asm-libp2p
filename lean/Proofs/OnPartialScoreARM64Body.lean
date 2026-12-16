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

def loadPath : List (Fin 40) := [14, 15, 16]
def cmpPath : List (Fin 40) := [17, 18]
theorem keepIndex (i : BitVec 5) (hi : 16 ≤ i.toNat) (j : BitVec 5) (hj : j.toNat < 16) :
    i ≠ j := by intro eq; subst i; omega

theorem readPeer (e : CallBoundary b s q) (d : Live s t (b+56)) (mem : t.mem = saved s) (p : ptr t = ptr s) (src : arg t = arg s) (ix : t.readReg64 .x4 = peer q) (hh : t.readReg64 .x3 = q.handle) (arow : t.readReg64 .x5 = q.header (row q)) :
    ∃ u, Part b s q (loadPath) t u ∧ Live s u (b+68) ∧ u.mem = saved s ∧ ptr u = ptr s ∧ arg u = arg s ∧ u.readReg64 .x4 = peer q ∧ u.readReg64 .x3 = expected q ∧ u.readReg64 .x5 = q.header (row q) := by
  have im := localImage e (savedAll s)
  have loc : Located b t loadPath := by
    simp [loadPath,Located,scalar,allowed,address,d.pc,mem,im,d.running,State.setPC,State.writeReg64]
  have tr : trace b t loadPath = loadPath.map (event b s q) := by
    simp [loadPath,trace,event,word,accesses,instructions,PeerRelease.ARM64.accesses,evalAddrMode,
      scalar,MemWidth.bytes,d.pc,State.setPC,State.writeReg64,address]
  refine ⟨roll b t loadPath,?_,⟨rfl,d.running,d.sp,d.fp,d.env,?_⟩,mem,p,src,ix,?_,arow⟩
  · unfold Part
    rw [← tr]
    exact loc.run
  · intro j h a b' c
    refine Eq.trans ?_ (d.regs j h a b' c)
    simp [loadPath,roll,scalar,State.setPC,State.readReg64,State.writeReg64,RegFile.read,RegFile.write,
      keepIndex j h 3#5 (by decide),keepIndex j h 6#5 (by decide)]
  · rw [expected,← hh]
    rfl

end Libp2p.OnPartialScore.ARM64
