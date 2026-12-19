import Models.CtlPruneARM64Post

namespace Libp2p.CtlPrune.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

def nameEvents (c : Call) : List Observation :=
  [(c.base+144,[]),
   (c.base+148,[]),
   (c.base+152,[]),
   (c.base+156,[]),
   (c.base+160,[]),
   (c.base+164,[.write (c.frame+56) 8]),
   (c.base+168,[.read (c.frame+112) 8]),
   (c.base+172,[.write (c.frame+64) 8]),
   (c.base+176,[])]

def badNameEvents (c : Call) : List Observation :=
  [(c.base+144,[]),
   (c.base+148,[]),
   (c.base+152,[]),
   (c.base+156,[])]

def extensionEvents (c : Call) : List Observation :=
  [(c.base+144,[]),
   (c.base+148,[]),
   (c.base+180,[]),
   (c.base+184,[])]

def badDelayEvents (c : Call) : List Observation :=
  [(c.base+144,[]),
   (c.base+148,[]),
   (c.base+180,[]),
   (c.base+184,[]),
   (c.base+188,[])]

def shortDelayEvents (c : Call) : List Observation :=
  [(c.base+144,[]),
   (c.base+148,[]),
   (c.base+180,[]),
   (c.base+184,[]),
   (c.base+188,[]),
   (c.base+192,[]),
   (c.base+196,[]),
   (c.base+200,[]),
   (c.base+204,[]),
   (c.base+212,[]),
   (c.base+216,[]),
   (c.base+220,[.write (c.frame+72) 8]),
   (c.base+224,[])]

def longDelayEvents (c : Call) : List Observation :=
  [(c.base+144,[]),
   (c.base+148,[]),
   (c.base+180,[]),
   (c.base+184,[]),
   (c.base+188,[]),
   (c.base+192,[]),
   (c.base+196,[]),
   (c.base+200,[]),
   (c.base+204,[]),
   (c.base+208,[]),
   (c.base+212,[]),
   (c.base+216,[]),
   (c.base+220,[.write (c.frame+72) 8]),
   (c.base+224,[])]


def updateEvents (c : Call) (r : PbNext.Response) : List Observation :=
  if r.key >>> 3 = 1 then
    if r.key &&& 7#64 = 2 then nameEvents c else badNameEvents c
  else if r.key >>> 3 = 3 then
    if r.key &&& 7#64 = 0 then
      if r.value < 86400 then shortDelayEvents c else longDelayEvents c
    else badDelayEvents c
  else extensionEvents c

end Libp2p.CtlPrune.ARM64
