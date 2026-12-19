import Models.CheckEventARM64Blocks

namespace Libp2p.CheckEvent.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

set_option maxRecDepth 100000
set_option maxHeartbeats 15000000
set_option linter.unusedSimpArgs false

def setupEvents (c : Call) : List Observation :=
  [(c.base,[.write c.frame 8,.write (c.frame+8) 8]),(c.base+4,[])]

def cleanupEvents (c : Call) : List Observation :=
  [(c.resume,[.read c.frame 8,.read (c.frame+8) 8]),(c.base+1252,[])]

def invalidEvents (c : Call) : List Observation :=
  [(c.base+1224,[]), (c.base+1228,[])]

def acceptEvents (c : Call) : List Observation :=
  [(c.base+1232,[]), (c.base+1236,[])]

def delegateEvents (c : Call) : List Observation :=
  [(c.base+1240,[]), (c.base+1244,[])]


end Libp2p.CheckEvent.ARM64
