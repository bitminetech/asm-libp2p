import Models.CtlPruneX86_64Post

namespace Libp2p.CtlPrune.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)

def nameEvents (c : Call) : List Observation :=
  [⟨c.base+169,4,none,none⟩,
   ⟨c.base+173,2,none,none⟩,
   ⟨c.base+175,4,none,none⟩,
   ⟨c.base+179,2,none,none⟩,
   ⟨c.base+181,3,none,none⟩,
   ⟨c.base+184,5,none,some ((c.frame+56),8)⟩,
   ⟨c.base+189,5,some ((c.frame+112),8),none⟩,
   ⟨c.base+194,5,none,some ((c.frame+64),8)⟩,
   ⟨c.base+199,5,none,none⟩]

def badNameEvents (c : Call) : List Observation :=
  [⟨c.base+169,4,none,none⟩,
   ⟨c.base+173,2,none,none⟩,
   ⟨c.base+175,4,none,none⟩,
   ⟨c.base+179,2,none,none⟩]

def extensionEvents (c : Call) : List Observation :=
  [⟨c.base+169,4,none,none⟩,
   ⟨c.base+173,2,none,none⟩,
   ⟨c.base+204,4,none,none⟩,
   ⟨c.base+208,6,none,none⟩]

def badDelayEvents (c : Call) : List Observation :=
  [⟨c.base+169,4,none,none⟩,
   ⟨c.base+173,2,none,none⟩,
   ⟨c.base+204,4,none,none⟩,
   ⟨c.base+208,6,none,none⟩,
   ⟨c.base+214,3,none,none⟩,
   ⟨c.base+217,6,none,none⟩]

def shortDelayEvents (c : Call) : List Observation :=
  [⟨c.base+169,4,none,none⟩,
   ⟨c.base+173,2,none,none⟩,
   ⟨c.base+204,4,none,none⟩,
   ⟨c.base+208,6,none,none⟩,
   ⟨c.base+214,3,none,none⟩,
   ⟨c.base+217,6,none,none⟩,
   ⟨c.base+223,7,none,none⟩,
   ⟨c.base+230,2,none,none⟩,
   ⟨c.base+239,7,none,none⟩,
   ⟨c.base+246,4,none,none⟩,
   ⟨c.base+250,5,none,some ((c.frame+72),8)⟩,
   ⟨c.base+255,5,none,none⟩]

def longDelayEvents (c : Call) : List Observation :=
  [⟨c.base+169,4,none,none⟩,
   ⟨c.base+173,2,none,none⟩,
   ⟨c.base+204,4,none,none⟩,
   ⟨c.base+208,6,none,none⟩,
   ⟨c.base+214,3,none,none⟩,
   ⟨c.base+217,6,none,none⟩,
   ⟨c.base+223,7,none,none⟩,
   ⟨c.base+230,2,none,none⟩,
   ⟨c.base+232,7,none,none⟩,
   ⟨c.base+239,7,none,none⟩,
   ⟨c.base+246,4,none,none⟩,
   ⟨c.base+250,5,none,some ((c.frame+72),8)⟩,
   ⟨c.base+255,5,none,none⟩]


def updateEvents (c : Call) (r : PbNext.Response) : List Observation :=
  if r.key >>> 3 = 1 then
    if r.key &&& 7#64 = 2 then nameEvents c else badNameEvents c
  else if r.key >>> 3 = 3 then
    if r.key &&& 7#64 = 0 then
      if r.value < 86400 then shortDelayEvents c else longDelayEvents c
    else badDelayEvents c
  else extensionEvents c

end Libp2p.CtlPrune.X86_64
