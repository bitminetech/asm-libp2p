import Proofs.QOpenedARM64Trace

namespace Libp2p.QOpened.ARM64
open Arm64
open PeerRelease.ARM64 (Access Observation Contains)
open VarintLength.ARM64 (ambient)

local instance equalPlacement : Stream.ARM64.Placement := streamPlacement

theorem publicTrace : PublicTraceClaim := by
  intro b s t q e f p src dest stack
  obtain ⟨x,left,_⟩ := verified e
  obtain ⟨y,right,_⟩ := verified f
  exact ⟨x,y,left,right,matched e f p src dest stack left right⟩

theorem equal : Discv5.Baseline.Equal requirements := by
  have mem : MemoryClaim := by
    intro b s q e
    obtain ⟨t,run,⟨_,_,_,safe⟩,_⟩ := verified e
    exact ⟨t,run,safe,Stream.ARM64.equal,StreamAbort.ARM64.equal,QConnOf.ARM64.equal,StreamNew.ARM64.equal,QReset.ARM64.equal,QStreamBind.ARM64.equal⟩
  have effects : EffectsClaim := by
    intro b s q e
    obtain ⟨t,run,⟨abi,code,mods,_⟩,ok⟩ := verified e
    exact ⟨t,run,abi,code,mods,ok⟩
  have ref : ReferenceClaim := by
    intro b s q e
    obtain ⟨t,run,⟨_,code,mods,_⟩,ok⟩ := verified e
    exact ⟨t,run,code,mods,ok⟩
  refine ⟨ref,?_,mem,?_,⟨mem,effects⟩,publicTrace,ref,
    ⟨timing,Stream.ARM64.equal.timing,StreamAbort.ARM64.equal.timing,QConnOf.ARM64.equal.timing,StreamNew.ARM64.equal.timing,QReset.ARM64.equal.timing,QStreamBind.ARM64.equal.timing,publicTrace⟩,effects⟩
  · intro b s q e
    obtain ⟨t,run,⟨abi,_⟩,_⟩ := verified e
    exact ⟨t,run,abi⟩
  · intro b s q e
    obtain ⟨t,run,_⟩ := verified e
    exact ⟨t,run,fun _ other => chainUnique other run,boundChain e run⟩

end Libp2p.QOpened.ARM64
