import Models.MplexFrameARM64Nested
import Models.MplexFrameARM64Events
import Requirements.MplexFrameARM64Closing
import Models.MplexFrameHistory
import Models.MplexFrameARM64Sites

namespace Libp2p.MplexFrame.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)



def validateEvents (c : Call) :=
  let first := leadEvents c ++ getLengthEvents c ++ tooLongEvents c
  if 1048576 < c.a.q.length.toNat then first else
  let second := first ++ getIDEvents c ++ badIDEvents c
  if c.a.q.header >>> 31 ≠ 0 then second else
    second ++ getFlagEvents c ++ reservedEvents c

def setupEvents (c : Call) := initFrameEvents c ++ findArgsEvents c ++ findCallEvents c

def putPrevEvents (c : Call) :=
  let ev := loadPrevEvents c ++ noPrevEvents c
  if c.a.q.finish.kill.free.prev = -1 then ev else ev ++ linkPrevEvents c

def putNextEvents (c : Call) :=
  let ev := loadNextEvents c ++ noNextEvents c
  if c.a.q.finish.kill.free.next = -1 then ev else ev ++ linkNextEvents c

def putPeerEvents (c : Call) :=
  let ev := getKindEvents c ++ otherKindEvents c
  if c.a.q.finish.kill.free.kind = 1 ∨ c.a.q.finish.kill.free.kind = 2 then
    let more := ev ++ getPeerEvents c ++ noPeerEvents c
    if c.a.q.finish.kill.free.peer = -1 then more else more ++ locatePeerEvents c ++ copyPeerEvents c
  else ev

def formEvents (c : Call) :=
  let ev := selectStreamEvents c ++ setHandleEvents c ++ skipReleaseEvents c
  if signal c.a.q = 4 then ev else
    ev ++ (setReleaseEvents c ++ copyConnEvents c ++ copyStreamEvents c) ++
      putPrevEvents c ++ putNextEvents c ++ putPeerEvents c


end Libp2p.MplexFrame.ARM64
