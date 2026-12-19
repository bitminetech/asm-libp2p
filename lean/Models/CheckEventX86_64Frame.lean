import Models.CheckEventX86_64Blocks

namespace Libp2p.CheckEvent.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)

set_option maxRecDepth 100000
set_option maxHeartbeats 15000000
set_option linter.unusedSimpArgs false

def setupEvents (c : Call) : List Observation :=
  [⟨c.base,4,none,none⟩]

def cleanupEvents (c : Call) : List Observation :=
  [⟨c.resume,4,none,none⟩,⟨c.base+1376,1,some (c.stack,8),none⟩]

def invalidEvents (c : Call) : List Observation :=
  [⟨c.base+1349,5,none,none⟩, ⟨c.base+1354,2,none,none⟩]

def acceptEvents (c : Call) : List Observation :=
  [⟨c.base+1356,5,none,none⟩, ⟨c.base+1361,2,none,none⟩]

def delegateEvents (c : Call) : List Observation :=
  [⟨c.base+1363,4,none,none⟩, ⟨c.base+1367,5,none,some (c.frame-8,8)⟩]


end Libp2p.CheckEvent.X86_64
