import Models.PeerScoreARM64Entry

namespace Libp2p.PeerScore.ARM64
open Arm64
open PeerRelease.ARM64 (Observation)

structure Linked (c : Call) (s : State) : Prop where
  index : PeerIdx.ARM64.HasImage c.peerIndex s.mem
  indexRange : c.peerIndex.toNat + 44 ≤ 2^64
  indexApart : ∀ x, c.owned x → ¬covers c.peerIndex 44 x
  indexOutside : ¬covers c.peerIndex 44 c.caller
  indexReturn : ¬covers c.peerIndex 44 (c.base+84)
  parameters : Params.ARM64.HasImage c.params s.mem
  parametersRange : c.params.toNat + 72 ≤ 2^64
  parametersApart : ∀ x, c.owned x → ¬covers c.params 72 x
  parametersOutside : ¬covers c.params 72 c.caller
  parametersReturn : ¬covers c.params 72 (c.base+132)
  pair : PeerTopicAt.ARM64.HasImage c.cell s.mem
  pairRange : c.cell.toNat + 36 ≤ 2^64
  pairApart : ∀ x, c.owned x → ¬covers c.cell 36 x
  pairOutside : ¬covers c.cell 36 c.caller
  pairReturn : ¬covers c.cell 36 (c.base+184)
  ip : IpCount.ARM64.HasImage c.count s.mem
  ipRange : c.count.toNat + 108 ≤ 2^64
  ipApart : ∀ x, c.owned x → ¬covers c.count 108 x
  ipOutside : ¬covers c.count 108 c.caller
  ipReturn : ¬covers c.count 108 (c.base+440)

inductive Event where
  | localStep (e : Observation)
  | index (e : PeerIdx.ARM64.Access)
  | parameters (e : Params.ARM64.Access)
  | pair (e : PeerTopicAt.ARM64.Access)
  | ip (e : IpCount.ARM64.Observation)

/-- Every child transition includes its checked entry and actual
    permissions, fetches and retirements up to the return instruction. -/
inductive Path (c : Call) : State → List Event → State → Prop
  | localSteps {s t es} (run : Segment c.base s es t) :
      Path c s (es.map Event.localStep) t
  | append {s t u xs ys} (a : Path c s xs t) (b : Path c t ys u) :
      Path c s (xs ++ ys) u
  | index {s t} (entry : PeerIdx.ARM64.Entry c.peerIndex s) (run : PeerIdx.ARM64.Run c.peerIndex s t) :
      Path c s ((PeerIdx.ARM64.callTrace c.peerIndex s).map Event.index) t
  | parameters {s t} (entry : Params.ARM64.Entry c.params s) (run : Params.ARM64.Run c.params s t) :
      Path c s ((Params.ARM64.callTrace c.params s).map Event.parameters) t
  | pair {s t} (entry : PeerTopicAt.ARM64.Entry c.cell s) (run : PeerTopicAt.ARM64.Run c.cell s t) :
      Path c s ((PeerTopicAt.ARM64.callTrace c.cell s).map Event.pair) t
  | ip {s t} (entry : IpCount.ARM64.CallBoundary c.count s c.a.extent c.a.peers c.a.q.entries)
      (run : IpCount.ARM64.Run c.count s t c.a.peers c.a.q.entries) :
      Path c s ((IpCount.ARM64.events c.count s c.a.peers c.a.q.entries).map Event.ip) t

end Libp2p.PeerScore.ARM64
