import Proofs.QOpenedX86_64Trace

namespace Libp2p.QOpened.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation Within)

local instance equalPlacement : Stream.X86_64.Placement := streamPlacement
local instance equalResetPlacement : QReset.X86_64.Placement := qResetPlacement

theorem publicTrace : PublicTraceClaim := by
  intro r b s t q e f p src dest stack
  obtain ⟨x,left,_⟩ := verified e
  obtain ⟨y,right,_⟩ := verified f
  exact ⟨x,y,left,right,matched e f p src dest stack left right⟩

theorem equal : Discv5.Baseline.Equal requirements := by
  have mem : MemoryClaim := by
    intro r b s q e
    obtain ⟨t,run,⟨_,_,_,safe⟩,_⟩ := verified e
    exact ⟨t,run,safe,Stream.X86_64.equal,StreamAbort.X86_64.equal,QConnOf.X86_64.equal,StreamNew.X86_64.equal,QReset.X86_64.equal,QStreamBind.X86_64.equal⟩
  have effects : EffectsClaim := by
    intro r b s q e
    obtain ⟨t,run,⟨abi,code,mods,_⟩,ok⟩ := verified e
    exact ⟨t,run,abi,code,mods,ok⟩
  have ref : ReferenceClaim := by
    intro r b s q e
    obtain ⟨t,run,⟨_,code,mods,_⟩,ok⟩ := verified e
    exact ⟨t,run,code,mods,ok⟩
  refine ⟨ref,?_,mem,?_,⟨mem,effects⟩,publicTrace,ref,
    ⟨timing,Stream.X86_64.equal.timing,StreamAbort.X86_64.equal.timing,QConnOf.X86_64.equal.timing,StreamNew.X86_64.equal.timing,QReset.X86_64.equal.timing,QStreamBind.X86_64.equal.timing,publicTrace⟩,effects⟩
  · intro r b s q e
    obtain ⟨t,run,⟨abi,_⟩,_⟩ := verified e
    exact ⟨t,run,abi⟩
  · intro r b s q e
    obtain ⟨t,run,_⟩ := verified e
    exact ⟨t,run,fun _ other => chainUnique other run,boundChain e run⟩

end Libp2p.QOpened.X86_64
