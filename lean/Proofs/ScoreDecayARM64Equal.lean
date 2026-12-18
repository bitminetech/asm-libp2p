import Proofs.ScoreDecayARM64Safe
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

theorem publicTrace : PublicTraceClaim := by
  intro b s t q v e f bp sp
  obtain ⟨x,left,_⟩ := verified e
  obtain ⟨y,right,_⟩ := verified f
  refine ⟨x,y,left,right,?_⟩
  intro k _
  refine ⟨by rw [bp,sp],?_⟩
  intro j _ w u m f' g h l
  obtain ⟨_,_,_,_,same⟩ := Decay.ARM64.equal.publicTrace _ _ _ h.entry l.entry
    (h.arg0.trans (by rw [l.arg0,bp])) (h.arg1.trans (by rw [l.arg1,bp]))
    (h.arg2.trans (by rw [bp]; exact l.arg2.symm))
    (h.back.trans l.back.symm) (h.counter.trans l.counter.symm)
    (h.factor.trans l.factor.symm) (h.threshold.trans l.threshold.symm)
  exact same

theorem equal : Discv5.Baseline.Equal requirements := by
  have mem : MemoryClaim := by
    intro b s q v e
    obtain ⟨t,run,_,_,foot,_⟩ := verified e
    exact ⟨t,run,foot,fun k hk => (safe b s q k hk).1,Decay.ARM64.equal⟩
  have eff : EffectsClaim := by
    intro b s q v e
    obtain ⟨t,run,_,abi,foot,_⟩ := verified e
    exact ⟨t,run,abi,foot⟩
  have ref : ReferenceClaim := by
    intro b s q v e
    obtain ⟨t,run,status,_,foot,snap⟩ := verified e
    exact ⟨t,run,status,snap,foot⟩
  refine ⟨ref,?_,mem,?_,⟨mem,eff⟩,publicTrace,⟨ref,eff⟩,
    ⟨timing,Decay.ARM64.equal.timing,publicTrace⟩,eff⟩
  · intro b s q v e
    obtain ⟨t,run,_,abi,_⟩ := verified e
    exact ⟨t,run,abi⟩
  · intro b s q v e
    obtain ⟨t,run,_⟩ := verified e
    exact ⟨t,run,(routePlan q).2,fun k hk => (safe b s q k hk).2,
      fun _ other => unique (piece:=Piece b s q) (op:=decay) (q:=q) deterministic other run⟩

end Libp2p.ScoreDecay.ARM64
