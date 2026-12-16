import Models.StreamMsOutARM64Contract
namespace Libp2p.StreamMsOut.ARM64
open Arm64
open PeerRelease.ARM64 (Access Observation Contains)
open VarintLength.ARM64 (ambient)



def firstTrace (b : Word) (s : State) (_q : Request) : List Observation :=
  [(b,[.write (frame s) 8,.write (frame s+8) 8]),
   (b+4,[]),
   (b+8,[.read (arg s) 8]),
   (b+12,[.write (frame s+16) 8,.write (frame s+24) 8]),
   (b+16,[.read (arg s+8) 8]),
   (b+20,[.write (frame s+32) 8,.write (frame s+40) 8]),
   (b+24,[]),
   (b+28,[]),
   (b+32,[]),
   (b+36,[])]

def middleTrace (b : Word) (s : State) : List Observation :=
  [(b+40,[.read (frame s+16) 8,.read (frame s+24) 8]),
   (b+44,[.read (frame s+48) 8]),
   (b+48,[.write (frame s+32) 8,.write (frame s+40) 8]),
   (b+52,[.write (frame s+48) 8]),
   (b+56,[]),
   (b+60,[]),
   (b+64,[])]

def endTrace (b : Word) (s : State) : List Observation :=
  [(b+68,[.read (frame s) 8,.read (frame s+8) 8]),
   (b+72,[])]

def Path (b : Word) (s x y z w t : State) (q : Request) :=
  Segment b s (firstTrace b s q) x ∧
  MsPut.ARM64.Run (b-10064) x y q.slice ∧
  Segment b y (middleTrace b s) z ∧
  StreamQueue.ARM64.Run (b+68016) z w q.queue ∧
  Segment b w (endTrace b s) t

def Run (b : Word) (s t : State) (q : Request) := ∃ x y z w, Path b s x y z w t q

def events (b : Word) (s x z : State) (q : Request) :=
  (firstTrace b s q, MsPut.ARM64.events (b-10064) x q.slice, middleTrace b s,
   StreamQueue.ARM64.events (b+68016) z q.queue, endTrace b s)

def steps (b : Word) (s x z : State) (q : Request) :=
  (firstTrace b s q).length + (MsPut.ARM64.events (b-10064) x q.slice).length +
    (middleTrace b s).length + (StreamQueue.ARM64.events (b+68016) z q.queue).length + (endTrace b s).length

end Libp2p.StreamMsOut.ARM64
