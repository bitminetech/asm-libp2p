import Models.OnUnsubscribeARM64Walk

namespace Libp2p.OnUnsubscribe.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

def tableEvents (c : Call) : List Observation :=
  [(c.base+144,[.write (c.frame+24) 8]),
   (c.base+148,[.write (c.frame+88) 8]),
   (c.base+152,[.read (c.frame+16) 8]),
   (c.base+156,[]),
   (c.base+160,[.write (c.frame+72) 8]),
   (c.base+164,[.read (c.a.state+1328) 8]),
   (c.base+168,[.write (c.frame+56) 8]),
   (c.base+172,[.read (c.a.state+1336) 8]),
   (c.base+176,[.write (c.frame+64) 8])]


def columnEvents (c : Call) : List Observation :=
  [(c.base+180,[.read (c.a.state+1352) 8]),
   (c.base+184,[]),
   (c.base+188,[.write (c.frame+40) 8]),
   (c.base+192,[.read (c.a.state+1360) 8]),
   (c.base+196,[]),
   (c.base+200,[]),
   (c.base+204,[])]


def limitsEvents (c : Call) : List Observation :=
  [(c.base+208,[.read (c.frame+112) 8]),
   (c.base+212,[.read (c.a.now) 8]),
   (c.base+216,[.write (c.frame+96) 8]),
   (c.base+220,[.read (c.a.state+840) 8]),
   (c.base+224,[.write (c.frame+104) 8]),
   (c.base+228,[])]


theorem setupEvents (c : Call) (i : Nat) : prepareEvents c i =
    flagEvents c i ++ tableEvents c ++ columnEvents c ++ limitsEvents c := by rfl

end Libp2p.OnUnsubscribe.ARM64
