import Proofs.OnOpenStreamX86_64Trace

namespace Libp2p.OnOpenStream.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation Within)

local instance equalPlacement : Peer.X86_64.Placement := peerPlacement

theorem publicTrace : PublicTraceClaim := by
  intro r b s t q bytes e len f p src dest stack
  obtain ⟨x,left,_⟩ := verified e
  obtain ⟨y,right,_⟩ := verified f
  refine ⟨x,y,left,right,?_⟩
  unfold Run at right
  rw [sameRoute len] at right
  exact matched e f p src dest stack len left right

theorem equal : Discv5.Baseline.Equal requirements := by
  have mem : MemoryClaim := by
    intro r b s q e
    obtain ⟨t,run,⟨_,_,_,safe⟩,_⟩ := verified e
    exact ⟨t,run,safe,Peer.X86_64.equal,HeapAlloc.X86_64.equal,Copy.X86_64.equal,StreamOpen.X86_64.equal,ActionReserve.X86_64.equal⟩
  have effects : EffectsClaim := by
    intro r b s q e
    obtain ⟨t,run,⟨abi,code,mods,_⟩,ok⟩ := verified e
    exact ⟨t,run,abi,code,mods,ok⟩
  have ref : ReferenceClaim := by
    intro r b s q e
    obtain ⟨t,run,⟨_,code,mods,_⟩,ok⟩ := verified e
    exact ⟨t,run,code,mods,ok⟩
  refine ⟨ref,?_,mem,?_,⟨mem,effects⟩,publicTrace,ref,
    ⟨timing,Peer.X86_64.equal.timing,HeapAlloc.X86_64.equal.timing,Copy.X86_64.equal.timing,StreamOpen.X86_64.equal.timing,ActionReserve.X86_64.equal.timing,publicTrace⟩,effects⟩
  · intro r b s q e
    obtain ⟨t,run,⟨abi,_⟩,_⟩ := verified e
    exact ⟨t,run,abi⟩
  · intro r b s q e
    obtain ⟨t,run,_⟩ := verified e
    exact ⟨t,run,fun _ other => chainUnique other run,boundChain e run⟩

end Libp2p.OnOpenStream.X86_64
