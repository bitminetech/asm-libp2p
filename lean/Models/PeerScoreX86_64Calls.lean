import Models.PeerScoreX86_64Entry

namespace Libp2p.PeerScore.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation)

def ipRights (rights : Rights) : IpCount.X86_64.Rights :=
  ⟨rights.read,rights.write,rights.execute⟩

structure Linked (rights : Rights) (c : Call) (s : Cpu) : Prop where
  stateCanonical : ∀ i < c.a.extent, canonical (c.a.state + word i) = true
  stackCanonical : ∀ x, c.stackBytes x → canonical x = true
  ipCode : IpCount.X86_64.CodeRights (ipRights rights) c.count
  ipBranches : IpCount.X86_64.Branches c.count
  index : PeerIdx.X86_64.ImageLoaded c.peerIndex s.mem
  indexRange : c.peerIndex.toNat + PeerIdx.X86_64.image.length ≤ 2^64
  indexApart : ∀ x, c.owned x → ¬covers c.peerIndex PeerIdx.X86_64.image.length x
  indexOutside : ¬covers c.peerIndex PeerIdx.X86_64.image.length c.caller
  indexReturn : ¬covers c.peerIndex PeerIdx.X86_64.image.length (c.base+83)
  indexCode : ∀ i < PeerIdx.X86_64.image.length, rights.execute (c.peerIndex+word i) 1
  parameters : Params.X86_64.ImageLoaded c.params s.mem
  parametersRange : c.params.toNat + Params.X86_64.image.length ≤ 2^64
  parametersApart : ∀ x, c.owned x → ¬covers c.params Params.X86_64.image.length x
  parametersOutside : ¬covers c.params Params.X86_64.image.length c.caller
  parametersReturn : ¬covers c.params Params.X86_64.image.length (c.base+146)
  parametersCode : ∀ i < Params.X86_64.image.length, rights.execute (c.params+word i) 1
  pair : PeerTopicAt.X86_64.ImageLoaded c.cell s.mem
  pairRange : c.cell.toNat + PeerTopicAt.X86_64.image.length ≤ 2^64
  pairApart : ∀ x, c.owned x → ¬covers c.cell PeerTopicAt.X86_64.image.length x
  pairOutside : ¬covers c.cell PeerTopicAt.X86_64.image.length c.caller
  pairReturn : ¬covers c.cell PeerTopicAt.X86_64.image.length (c.base+222)
  pairCode : ∀ i < PeerTopicAt.X86_64.image.length, rights.execute (c.cell+word i) 1
  ip : IpCount.X86_64.ImageLoaded c.count s.mem
  ipRange : c.count.toNat + IpCount.X86_64.image.length ≤ 2^64
  ipApart : ∀ x, c.owned x → ¬covers c.count IpCount.X86_64.image.length x
  ipOutside : ¬covers c.count IpCount.X86_64.image.length c.caller
  ipReturn : ¬covers c.count IpCount.X86_64.image.length (c.base+631)

inductive Event where
  | localStep (e : Observation)
  | index (e : PeerIdx.X86_64.Event)
  | parameters (e : Params.X86_64.Event)
  | pair (e : PeerTopicAt.X86_64.Event)
  | ip (e : Observation)

inductive Path (rights : Rights) (c : Call) : Cpu → List Event → Cpu → Prop
  | localSteps {s t es} (run : Segment rights c.base s es t) :
      Path rights c s (es.map Event.localStep) t
  | append {s t u xs ys} (a : Path rights c s xs t) (b : Path rights c t ys u) :
      Path rights c s (xs ++ ys) u
  | index {s t} (entry : PeerIdx.X86_64.Entry c.peerIndex s) (run : PeerIdx.X86_64.Run c.peerIndex s t) :
      Path rights c s ((PeerIdx.X86_64.callTrace c.peerIndex s).map Event.index) t
  | parameters {s t} (entry : Params.X86_64.Entry c.params s) (run : Params.X86_64.Run c.params s t) :
      Path rights c s ((Params.X86_64.callTrace c.params s).map Event.parameters) t
  | pair {s t} (entry : PeerTopicAt.X86_64.Entry c.cell s) (run : PeerTopicAt.X86_64.Run c.cell s t) :
      Path rights c s ((PeerTopicAt.X86_64.callTrace c.cell s).map Event.pair) t
  | ip {s t} (entry : IpCount.X86_64.Boundary (ipRights rights) c.count s c.a.extent c.a.peers c.a.q.entries)
      (run : IpCount.X86_64.Run (ipRights rights) c.count s t c.a.peers c.a.q.entries) :
      Path rights c s ((IpCount.X86_64.events c.count s c.a.peers c.a.q.entries).map Event.ip) t

end Libp2p.PeerScore.X86_64
