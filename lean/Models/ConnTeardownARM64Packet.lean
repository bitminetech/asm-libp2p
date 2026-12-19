import Models.ConnTeardownARM64Events

namespace Libp2p.ConnTeardown.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

def prefixEvents (c : Call) (r : StreamKill.Request) :=
  readHeadEvents c ++ emptyEvents c ++ tablesEvents c ++ streamOffsetEvents c ++ streamPointerEvents c ++ allocationsEvents c r ++ ownerEvents c ++ countsEvents c ++ metadataEvents c r ++ queueEvents c r ++ generationEvents c r ++ stampEvents c ++ linksEvents c r

def nextEvents (c : Call) (r : StreamKill.Request) :=
  if r.free.next = -1 then lastLinkEvents c else lastLinkEvents c ++ followingEvents c

def rowEvents (c : Call) (r : StreamKill.Request) :=
  peerOffsetOfEvents c ++ rowPointerEvents c ++ outgoingEvents c r ++ readyEvents c r

def optionalEvents (c : Call) (r : StreamKill.Request) :=
  if r.free.peer = -1 then readPeerEvents c r ++ missingEvents c else
    readPeerEvents c r ++ missingEvents c ++ rowEvents c r

def gossipEvents (c : Call) (r : StreamKill.Request) :=
  if r.kind - 1 < 2 then
    (readKindEvents c r ++ skipKindEvents c) ++ optionalEvents c r
  else readKindEvents c r ++ skipKindEvents c

def prepareEvents (c : Call) (r : StreamKill.Request) :=
  prefixEvents c r ++ nextEvents c r ++ gossipEvents c r ++ killArgsEvents c


end Libp2p.ConnTeardown.ARM64
