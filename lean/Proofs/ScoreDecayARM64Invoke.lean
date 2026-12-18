import Proofs.DecayARM64Equal
import Proofs.ScoreDecayARM64Invariant
namespace Libp2p.ScoreDecay.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 2600000
set_option linter.unusedSimpArgs false

variable {v w : Store} {b : Word} {s t u : State} {q : Request} {m n : Memory}

open StreamReset.ARM64 (widen thenWrite Kept)

theorem invoke (e : Boundary b s q v) {k : Edge} (ok : k.ok q) {j : Job} (jobs : k.work q = [j])
    (slot : Slot q j) (back : resume b k = location b (k.dst q))
    (d : Frame s q t w) (h : Prepared b s q k j t) :
    ∃ u, Child b s k j w t u ∧ Frame s q u (applyOne decay w j) ∧ Ready b s q u (k.dst q) := by
  have en := e.loader k ok j (by rw [jobs]; simp) t (readyCall d h)
  obtain ⟨pc,sp,linkRet,arg0,arg1,arg2,cur⟩ := h
  have c0 : Decay.ARM64.counter t = w j.counter := by
    unfold Decay.ARM64.counter
    rw [arg0]
    exact d.data.field (.counter slot)
  have c1 : Decay.ARM64.factor t = w j.factor := by
    unfold Decay.ARM64.factor
    rw [arg1]
    exact d.data.field (.factor slot)
  have c2 : Decay.ARM64.threshold t = w 976 := by
    unfold Decay.ARM64.threshold
    change Memory.read64 t.mem (t.readReg64 .x2) = _
    rw [arg2]
    exact d.data.field .threshold
  have hval : Decay.ARM64.output t = decay (w j.counter) (w j.factor) (w 976) := by
    unfold Decay.ARM64.output
    rw [c0,c1,c2]
    rfl
  obtain ⟨u,run,_,det,_⟩ := Decay.ARM64.equal.termination _ _ en
  obtain ⟨y,r1,_,mem,_⟩ := Decay.ARM64.equal.reference _ _ en
  have same := det _ r1; subst y
  obtain ⟨x,r2,retPc,retSp,live,gpr,vectors⟩ := Decay.ARM64.equal.abi _ _ en
  have same := det _ r2; subst x
  obtain ⟨z,r3,env,fp⟩ := Decay.ARM64.equal.effects _ _ en
  have same := det _ r3; subst z
  unfold Decay.ARM64.referenceMemory at mem
  rw [arg0,hval] at mem
  obtain ⟨st,data⟩ := stateWrite e d.stable d.data slot
  rw [← mem] at st data
  refine ⟨_,⟨en,arg0,arg1,arg2,linkRet,c0,c1,c2,run⟩,?_,?_⟩

  · refine ⟨st,data,live.trans d.running, (gpr 29 (by decide)).trans d.fp,
      env.trans d.output,?_,?_⟩
    · intro i hi h29 h30
      exact (gpr i (by intro h; subst i; contradiction)).trans (d.kept i hi h29 h30)
    · exact fun i hi => (vectors i hi).trans (d.vectors i hi)
  · refine ⟨retPc.trans (linkRet.trans back),retSp.trans sp,?_⟩
    have g3 : u.readReg64 .x3 = t.readReg64 .x3 := gpr 3 (by decide)
    have g4 : u.readReg64 .x4 = t.readReg64 .x4 := gpr 4 (by decide)
    have g5 : u.readReg64 .x5 = t.readReg64 .x5 := gpr 5 (by decide)
    have g6 : u.readReg64 .x6 = t.readReg64 .x6 := gpr 6 (by decide)
    have g7 : u.readReg64 .x7 = t.readReg64 .x7 := gpr 7 (by decide)
    have g8 : u.readReg64 .x8 = t.readReg64 .x8 := gpr 8 (by decide)
    generalize k.dst q = spot at cur ⊢
    cases spot <;> first | exact True.intro | simpa only [registers,cursor,g3,g4,g5,g6,g7,g8] using cur

end Libp2p.ScoreDecay.ARM64
