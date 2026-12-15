import Requirements.StreamRemoteFinX86_64Equal
import Proofs.StreamRemoteFinX86_64Dup
import Proofs.StreamRemoteFinX86_64Ignore
import Proofs.StreamRemoteFinX86_64Close
import Proofs.StreamRemoteFinX86_64Hidden
import Proofs.StreamRemoteFinX86_64Small
import Proofs.StreamRemoteFinX86_64Emit
namespace Libp2p.StreamRemoteFin.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}


theorem check (e : Boundary r b s q) : Check r b s q := by
  by_cases hc : closed q
  · exact dupPath e hc
  by_cases ha : q.kind = 3#64
  · by_cases hr : reported q
    · by_cases hf : fits q
      · exact emitPath e hc ha hr hf
      exact smallPath e hc ha hr hf
    exact hiddenPath e hc ha hr
  by_cases hm : mirror q
  · exact closePath e hc ha hm
  exact ignorePath e hc ha hm

theorem verified (e : Boundary r b s q) :
    ∃ t, Run r b s t q ∧ Preserved s t ∧ t.regs.rax = status q ∧
      t.mem = result s q ∧ Footprint s t q := by
  obtain ⟨loc,tr,ok,abi,st,mem⟩ := check e
  have run := loc.run e.code (by rw [tr];exact ok)
  rw [tr] at run
  refine ⟨_,run,abi,st,mem,?_⟩
  unfold Footprint
  rw [mem]
  have h := stableResult s q
  exact h

theorem bound (b : Word) (s : Cpu) (q : Request) : (events b s q).length ≤ 35 := by
  unfold events route
  repeat' split
  all_goals simp

theorem publicTrace : PublicTraceClaim := by
  intro r b s t q es et a d h stack
  obtain ⟨_,left,_⟩ := verified es
  obtain ⟨_,right,_⟩ := verified et
  exact ⟨_,_,left,right,by simp only [events,a,d,h,stack]⟩

theorem equal : Discv5.Baseline.Equal requirements := by
  have mem : MemoryClaim := by
    intro r b s q e
    obtain ⟨_,run,_,_,_,safe⟩ := verified e
    exact ⟨_,run,safe⟩
  have effects : EffectsClaim := by
    intro r b s q e
    obtain ⟨_,run,abi,_,mods,_⟩ := verified e
    exact ⟨_,run,abi,mods⟩
  refine ⟨?_,?_,mem,?_,⟨mem,effects⟩,publicTrace,?_,⟨by decide +kernel,publicTrace⟩,effects⟩
  all_goals
    intro r b s q e
    obtain ⟨t,run,abi,status,mods,_⟩ := verified e
  · exact ⟨t,run,status,mods,outcome q⟩
  · exact ⟨t,run,abi⟩
  · exact ⟨t,run,bound b s q,fun _ other => segment_unique other run rfl⟩
  · exact ⟨t,run,status,mods⟩



end Libp2p.StreamRemoteFin.X86_64
