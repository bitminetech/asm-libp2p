import Proofs.GSSendPartialARM64Restore
namespace Libp2p.GSSendPartial.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 300000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}

open SeenFind (AtByte)

theorem verified (e : CallBoundary b s q) :
    ∃ t, Run b s t q ∧ Preserved s t ∧ ptr t = 0 ∧ t.mem = result b s q ∧ Footprint s t q := by
  obtain ⟨v,body,ready,closed⟩ := executeBody e
  obtain ⟨t,exit,abi,status,mem⟩ := finish e ready closed
  refine ⟨t,⟨v,body,exit⟩,abi,status,mem,?_⟩
  unfold Footprint
  rw [mem]
  have st := thenWrite (widen (spilled s) (Q:=footprint s q) (fun _ h => .inl (.inl h)))
    (widen closed (fun x z => z.elim (workInside s q x) (fun a => .inl (.inr (.inr a)))))
  exact ⟨st.1,st.2.2.2⟩

theorem publicTrace : PublicTraceClaim := by
  intro b s t q es et same input stack ev
  obtain ⟨_,left,_⟩ := verified es
  obtain ⟨_,right,_⟩ := verified et
  exact ⟨_,_,left,right,traceEq b q same input stack ev⟩

theorem equal : Discv5.Baseline.Equal requirements := by
  have mem : MemoryClaim := by
    refine ⟨?_,GSRpc.ARM64.equal,GSPush.ARM64.equal⟩
    intro b s q e
    obtain ⟨_,run,_,_,_,safe⟩ := verified e
    exact ⟨_,run,safe⟩
  have effects : EffectsClaim := by
    intro b s q e
    obtain ⟨_,run,abi,_,mods,_⟩ := verified e
    exact ⟨_,run,abi,mods⟩
  refine ⟨?_,?_,mem,?_,⟨mem,effects⟩,publicTrace,?_,
    ⟨by decide +kernel,GSRpc.ARM64.equal.timing,GSPush.ARM64.equal.timing,publicTrace⟩,effects⟩
  all_goals
    intro b s q e
    obtain ⟨t,run,abi,status,mods,_⟩ := verified e
  · exact ⟨t,run,status,mods,outcome e.valid⟩
  · exact ⟨t,run,abi⟩
  · exact ⟨t,run,bound e.valid run,fun _ other => unique other run⟩
  · exact ⟨t,run,status,mods⟩

end Libp2p.GSSendPartial.ARM64
