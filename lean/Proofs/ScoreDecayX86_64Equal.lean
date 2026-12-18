import Proofs.ScoreDecayX86_64Safe
namespace Libp2p.ScoreDecay.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 2600000
set_option linter.unusedSimpArgs false

variable {v w : Store} {r : Rights} {b : Val} {s t u : Cpu} {q : Request}


variable {m n : Mem}
open StreamQueue.X86_64 (weaken self)


theorem publicTrace : PublicTraceClaim := by
  intro r b s t q v e f bp sp
  obtain ⟨x,left,_⟩ := verified e
  obtain ⟨y,right,_⟩ := verified f
  refine ⟨x,y,left,right,?_⟩
  intro k _
  refine ⟨by rw [bp,sp],?_⟩
  intro j _ w u m f' g h l
  obtain ⟨_,_,_,_,same⟩ := Decay.X86_64.equal.publicTrace _ _ _ h.entry l.entry
    (h.arg0.trans (by rw [l.arg0,bp])) (h.arg1.trans (by rw [l.arg1,bp]))
    (h.arg2.trans (by rw [bp]; exact l.arg2.symm)) (h.linkSlot.trans (by rw [l.linkSlot]; unfold link; rw [sp]))
    (h.back.trans l.back.symm) (h.counter.trans l.counter.symm)
    (h.factor.trans l.factor.symm) (h.threshold.trans l.threshold.symm)
  exact same

theorem equal : Discv5.Baseline.Equal requirements := by
  have mem : MemoryClaim := by
    intro r b s q v e
    obtain ⟨t,run,_,_,foot,_⟩ := verified e
    exact ⟨t,run,foot,fun k hk => (safe b s q k hk).1,Decay.X86_64.equal⟩
  have eff : EffectsClaim := by
    intro r b s q v e
    obtain ⟨t,run,_,abi,foot,_⟩ := verified e
    exact ⟨t,run,abi,foot⟩
  have ref : ReferenceClaim := by
    intro r b s q v e
    obtain ⟨t,run,status,_,foot,snap⟩ := verified e
    exact ⟨t,run,status,snap,foot⟩
  refine ⟨ref,?_,mem,?_,⟨mem,eff⟩,publicTrace,⟨ref,eff⟩,
    ⟨timing,Decay.X86_64.equal.timing,publicTrace⟩,eff⟩
  · intro r b s q v e
    obtain ⟨t,run,_,abi,_⟩ := verified e
    exact ⟨t,run,abi⟩
  · intro r b s q v e
    obtain ⟨t,run,_⟩ := verified e
    exact ⟨t,run,(routePlan q).2,fun k hk => (safe b s q k hk).2,
      fun _ other => unique (piece:=Piece r b s q) (op:=decay) (q:=q) deterministic other run⟩

end Libp2p.ScoreDecay.X86_64
