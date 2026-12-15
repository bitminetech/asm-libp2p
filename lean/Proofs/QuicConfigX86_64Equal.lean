import Proofs.QuicConfigX86_64Check
import Requirements.QuicConfigX86_64Equal
namespace Libp2p.QuicConfig.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}


theorem verified (e : Boundary r b s q) :
    ∃ t, Run r b s t q ∧ Preserved s t ∧ t.regs.rax = 0#64 ∧
      t.mem = result s q ∧ Footprint s t q := by
  obtain ⟨loc,tr,ok,abi,st,mem⟩ := check e
  have run := loc.run e.code (by rw [tr];exact ok)
  rw [tr] at run
  refine ⟨_,run,abi,st,mem,?_⟩
  unfold Footprint
  rw [mem]
  have h := stable s q 24 (by decide)
  exact h

theorem bound (b : Word) (s : Cpu) : (events b s).length ≤ 46 := by simp [events]

theorem publicTrace : PublicTraceClaim := by
  intro r b s t q u es et a d stack
  obtain ⟨_,left,_⟩ := verified es
  obtain ⟨_,right,_⟩ := verified et
  exact ⟨_,_,left,right,by simp only [events,a,d,stack]⟩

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
  · exact ⟨t,run,status,mods,outcome e.valid⟩
  · exact ⟨t,run,abi⟩
  · exact ⟨t,run,bound b s,fun _ other => segment_unique other run rfl⟩
  · exact ⟨t,run,status,mods⟩



end Libp2p.QuicConfig.X86_64
