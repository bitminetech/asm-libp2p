import Proofs.OnOpenStreamARM64Trace

namespace Libp2p.OnOpenStream.ARM64
open Arm64
open PeerRelease.ARM64 (Access Observation Contains)
open VarintLength.ARM64 (ambient)

local instance equalPlacement : Peer.ARM64.Placement := peerPlacement

theorem publicTrace : PublicTraceClaim := by
  intro b s t q bytes e len f p src dest stack
  obtain ⟨x,left,_⟩ := verified e
  obtain ⟨y,right,_⟩ := verified f
  refine ⟨x,y,left,right,?_⟩
  unfold Run at right
  rw [sameRoute len] at right
  exact matched e f p src dest stack len left right

theorem equal : Discv5.Baseline.Equal requirements := by
  have mem : MemoryClaim := by
    intro b s q e
    obtain ⟨t,run,⟨_,_,_,safe⟩,_⟩ := verified e
    exact ⟨t,run,safe,Peer.ARM64.equal,HeapAlloc.ARM64.equal,Copy.ARM64.equal,StreamOpen.ARM64.equal,ActionReserve.ARM64.equal⟩
  have effects : EffectsClaim := by
    intro b s q e
    obtain ⟨t,run,⟨abi,code,mods,_⟩,ok⟩ := verified e
    exact ⟨t,run,abi,code,mods,ok⟩
  have ref : ReferenceClaim := by
    intro b s q e
    obtain ⟨t,run,⟨_,code,mods,_⟩,ok⟩ := verified e
    exact ⟨t,run,code,mods,ok⟩
  refine ⟨ref,?_,mem,?_,⟨mem,effects⟩,publicTrace,ref,
    ⟨timing,Peer.ARM64.equal.timing,HeapAlloc.ARM64.equal.timing,Copy.ARM64.equal.timing,StreamOpen.ARM64.equal.timing,ActionReserve.ARM64.equal.timing,publicTrace⟩,effects⟩
  · intro b s q e
    obtain ⟨t,run,⟨abi,_⟩,_⟩ := verified e
    exact ⟨t,run,abi⟩
  · intro b s q e
    obtain ⟨t,run,_⟩ := verified e
    exact ⟨t,run,fun _ other => chainUnique other run,boundChain e run⟩

end Libp2p.OnOpenStream.ARM64
