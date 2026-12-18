import Proofs.GossipPeerUpARM64Trace

namespace Libp2p.GossipPeerUp.ARM64
open Arm64
open PeerRelease.ARM64 (Access Observation Contains)
open VarintLength.ARM64 (ambient)

theorem publicTrace : PublicTraceClaim := by
  intro b s t q bytes e len f p src stack
  obtain ⟨x,left,_⟩ := verified e
  obtain ⟨y,right,_⟩ := verified f
  refine ⟨x,y,left,right,?_⟩
  unfold Run at right
  rw [sameRoute len] at right
  exact matched e f p src stack len left right

theorem equal : Discv5.Baseline.Equal requirements := by
  have mem : MemoryClaim := by
    intro b s q e
    obtain ⟨t,run,⟨_,_,_,safe⟩,_⟩ := verified e
    exact ⟨t,run,safe,DwRing.ARM64.equal,Zero.ARM64.equal,StreamOpen.ARM64.equal,StreamIndex.ARM64.equal⟩
  have effects : EffectsClaim := by
    intro b s q e
    obtain ⟨t,run,⟨abi,code,mods,_⟩,ok⟩ := verified e
    exact ⟨t,run,abi,code,mods,ok⟩
  have ref : ReferenceClaim := by
    intro b s q e
    obtain ⟨t,run,⟨_,code,mods,_⟩,ok⟩ := verified e
    exact ⟨t,run,code,mods,ok⟩
  refine ⟨ref,?_,mem,?_,⟨mem,effects⟩,publicTrace,ref,
    ⟨timing,DwRing.ARM64.equal.timing,Zero.ARM64.equal.timing,StreamOpen.ARM64.equal.timing,StreamIndex.ARM64.equal.timing,publicTrace⟩,effects⟩
  · intro b s q e
    obtain ⟨t,run,⟨abi,_⟩,_⟩ := verified e
    exact ⟨t,run,abi⟩
  · intro b s q e
    obtain ⟨t,run,_⟩ := verified e
    exact ⟨t,run,fun _ other => chainUnique other run,boundChain e run⟩

end Libp2p.GossipPeerUp.ARM64
