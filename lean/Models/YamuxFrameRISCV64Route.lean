import Models.YamuxFrameRISCV64Nested
import Models.YamuxFrameRISCV64Events
import Requirements.YamuxFrameRISCV64Closing
import Models.YamuxFrameHistory
import Models.YamuxFrameRISCV64Sites
noncomputable section

namespace Libp2p.YamuxFrame.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM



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
  if flags c.a.q &&& 8 = 0 then ev else
    ev ++ (setReleaseEvents c ++ copyConnEvents c ++ copyStreamEvents c) ++
      putPrevEvents c ++ putNextEvents c ++ putPeerEvents c


end Libp2p.YamuxFrame.RISCV64
