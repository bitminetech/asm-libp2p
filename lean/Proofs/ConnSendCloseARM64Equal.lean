import Requirements.ConnSendCloseARM64Equal
import Proofs.ConnSendCloseARM64Quic
import Proofs.ConnSendCloseARM64Small
import Proofs.ConnSendCloseARM64Emit
namespace Libp2p.ConnSendClose.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}

theorem check (e : CallBoundary b s q) : Check b s q := by
  by_cases hc : quic q
  · exact quicPath e hc
  by_cases hf : fits q
  · exact emitPath e hc hf
  exact smallPath e hc hf

theorem verified (e : CallBoundary b s q) :
    ∃ t, Run b s t q ∧ Preserved s t ∧ ptr t = status q ∧
      t.mem = result s q ∧ Footprint s t q := by
  obtain ⟨loc,tr,abi,st,mem⟩ := check e
  have run := loc.run
  rw [tr] at run
  refine ⟨_,run,abi,st,mem,?_⟩
  unfold Footprint
  rw [mem]
  have h := stableResult s q
  exact ⟨h.1,h.2.2.2⟩

theorem bound (b : Word) (s : State) (q : Request) : (events b s q).length ≤ 24 := by
  unfold events route
  repeat' split
  all_goals simp

theorem publicTrace : PublicTraceClaim := by
  intro b s t q es et a d h
  obtain ⟨_,left,_⟩ := verified es
  obtain ⟨_,right,_⟩ := verified et
  exact ⟨_,_,left,right,by simp only [events,a,d,h]⟩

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
  · exact ⟨t,run,status,mods,outcome q⟩
  · exact ⟨t,run,abi⟩
  · exact ⟨t,run,bound b s q,fun _ other => segment_unique other run rfl⟩
  · exact ⟨t,run,status,mods⟩



end Libp2p.ConnSendClose.ARM64
