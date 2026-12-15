import Models.OnStreamResetARM64Contract

namespace Libp2p.OnStreamReset.ARM64
open Arm64
open PeerRelease.ARM64 (Access Observation Contains)
open VarintLength.ARM64 (ambient)


def before (b : Word) (s : State) (q : Request) : List Observation :=
  let p := OnStreamClose.record (ptr s) q.row
  OnStreamClose.route q.row
    [(b,[.write (frame s) 8,.write (frame s+8) 8]), (b+4,[]), (b+8,[.read (arg s+16) 8]), (b+12,[]), (b+16,[.read (ptr s+1320) 8]), (b+20,[]), (b+24,[])]
    [(b+28,[]), (b+32,[.read (ptr s+1312) 8]), (b+36,[]), (b+40,[]), (b+44,[.read p 8]), (b+48,[]), (b+52,[]), (b+56,[])]
    [(b+60,[]), (b+64,[])]
    [(b+68,[.read (p+32) 8]), (b+72,[]), (b+76,[])]
    [(b+80,[.read (p+24) 8]), (b+84,[])]
    [(b+88,[.write (frame s+16) 8]), (b+92,[]), (b+96,[])]
    []

def resume (b : Word) (s : State) : List Observation := [(b+100,[]), (b+104,[.read (frame s) 8,.read (frame s+8) 8]), (b+108,[])]

def events (b : Word) (s : State) (q : Request) :=
  before b s q ++ (if found q then StreamReset.ARM64.events (b+464) (seed b s q) q.reset else []) ++ resume b s

def Run (b : Word) (s t : State) (q : Request) :=
  ∃ u, Segment b s (before b s q) u ∧
    (if found q then ∃ v, StreamReset.ARM64.CallBoundary (b+464) u q.reset ∧
      StreamReset.ARM64.Run (b+464) u v q.reset ∧
      StreamReset.ARM64.events (b+464) u q.reset = StreamReset.ARM64.events (b+464) (seed b s q) q.reset ∧
      Segment b v (resume b s) t
    else Segment b u (resume b s) t)

end Libp2p.OnStreamReset.ARM64
