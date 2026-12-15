import Proofs.QuicConfigARM64Check
import Requirements.QuicConfigARM64Equal
namespace Libp2p.QuicConfig.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}

theorem verified (e : CallBoundary b s q) :
    ∃ t, Run b s t q ∧ Preserved s t ∧ ptr t = 0#64 ∧
      t.mem = result s q ∧ Footprint s t q := by
  obtain ⟨_,run,abi,st,mem⟩ := check e
  refine ⟨_,run,abi,st,mem,?_⟩
  unfold Footprint
  rw [mem]
  have h := stable s q 24 (by decide)
  exact ⟨h.1,h.2.2.2⟩

theorem bound (b : Word) (s : State) : (events b s).length ≤ 48 := by simp [events]

theorem publicTrace : PublicTraceClaim := by
  intro b s t q u es et a d
  obtain ⟨_,left,_⟩ := verified es
  obtain ⟨_,right,_⟩ := verified et
  exact ⟨_,_,left,right,by simp only [events,a,d]⟩

theorem equal : Discv5.Baseline.Equal requirements := by
  have mem : MemoryClaim := by
    intro b s q e
    obtain ⟨_,run,_,_,_,safe⟩ := verified e
    exact ⟨_,run,safe⟩
  have effects : EffectsClaim := by
    intro b s q e
    obtain ⟨_,run,abi,_,mods,_⟩ := verified e
    exact ⟨_,run,abi,mods⟩
  refine ⟨?_,?_,mem,?_,⟨mem,effects⟩,publicTrace,?_,⟨by decide +kernel,publicTrace⟩,effects⟩
  all_goals
    intro b s q e
    obtain ⟨t,run,abi,status,mods,_⟩ := verified e
  · exact ⟨t,run,status,mods,outcome e.valid⟩
  · exact ⟨t,run,abi⟩
  · exact ⟨t,run,bound b s,fun _ other => segment_unique other run rfl⟩
  · exact ⟨t,run,status,mods⟩



end Libp2p.QuicConfig.ARM64
