import Models.ConnTeardownRISCV64Events
noncomputable section

namespace Libp2p.ConnTeardown.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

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


end Libp2p.ConnTeardown.RISCV64
