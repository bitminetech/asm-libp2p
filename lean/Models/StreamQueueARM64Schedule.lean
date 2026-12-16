import Models.StreamQueueARM64Contract
namespace Libp2p.StreamQueue.ARM64
open Arm64
open PeerRelease.ARM64 (Access Observation Contains)
open VarintLength.ARM64 (ambient)



def copyTrace (step : Word → Word → List Observation) (a d : Word) : Nat → List Observation
  | 0 => []
  | n+1 => step a d ++ copyTrace step (a+1) (d+1) n

def startTrace (b : Word) (s : State) : List Observation :=
  [(b,[.write (frame s) 8,.write (frame s+8) 8]),
   (b+4,[]),
   (b+8,[.read (arg s+8) 8]),
   (b+12,[])]
def saveTrace (b : Word) (s : State) : List Observation :=
  [(b+16,[.write (frame s+16) 8,.write (frame s+24) 8]),
   (b+20,[.write (frame s+32) 8]),
   (b+24,[])]
def checkTrace (b : Word) (s : State) : List Observation :=
  [(b+28,[.read (frame s+16) 8,.read (frame s+24) 8]),
   (b+32,[.read (frame s+32) 8]),
   (b+36,[.read (arg s) 8]),
   (b+40,[])]
def inspectTrace (b : Word) (s : State) (q : Request) : List Observation :=
  [(b+44,[.read (arg s+16) 8]),
   (b+48,[]),
   (b+52,[.read (arg s+8) 8]),
   (b+56,[.read (slot (ptr s) q+96) 8]),
   (b+60,[.read (slot (ptr s) q+104) 8]),
   (b+64,[]),
   (b+68,[])]
def headTrace (b : Word) (s : State) (q : Request) : List Observation :=
  [(b+72,[.write (slot (ptr s) q+88) 8]),
   (b+76,[])]
def tailTrace (b : Word) (s : State) (t : Nat) : List Observation :=
  [(b+80,[]),
   (b+84,[.write (ptr s+word t) 8])]
def commitTrace (b : Word) (s : State) (q : Request) : List Observation :=
  [(b+88,[.write (slot (ptr s) q+96) 8]),
   (b+92,[]),
   (b+96,[.write (slot (ptr s) q+104) 8]),
   (b+100,[]),
   (b+104,[])]
def copyStep (b : Word) (a d : Word) : List Observation :=
  [(b+108,[.read (a) 1]),
   (b+112,[.write (d) 1]),
   (b+116,[]),
   (b+120,[]),
   (b+124,[]),
   (b+128,[])]
def okTrace (b : Word) : List Observation :=
  [(b+132,[]),
   (b+136,[])]
def failTrace (b : Word) : List Observation :=
  [(b+140,[])]
def endTrace (b : Word) (s : State) : List Observation :=
  [(b+144,[.read (frame s) 8,.read (frame s+8) 8]),
   (b+148,[])]

def allocTrace (b : Word) (s : State) (q : Request) :=
  GSAlloc.ARM64.events (b-272) s q.heap
def firstTrace (b : Word) (s : State) :=
  startTrace b s ++ saveTrace b s
def emptyTrace (b : Word) (s : State) :=
  startTrace b s ++ okTrace b
def attachTrace (b : Word) (s : State) (q : Request) :=
  match q.tail with
  | none => headTrace b s q
  | some t => tailTrace b s t
def bodyTrace (b : Word) (s : State) (q : Request) :=
  copyTrace (copyStep b) (src s) (dst (ptr s) q) q.count
def middleTrace (b : Word) (s : State) (q : Request) :=
  checkTrace b s ++
    (if q.offset = 0 then failTrace b else
      inspectTrace b s q ++ attachTrace b s q ++ commitTrace b s q ++
        bodyTrace b s q ++ okTrace b)
def events (b : Word) (s : State) (q : Request) :=
  (if q.count = 0 then emptyTrace b s else
    firstTrace b s ++ allocTrace b s q ++ middleTrace b s q) ++ endTrace b s

def Run (b : Word) (s t : State) (q : Request) :=
  ∃ v, (if q.count = 0 then Segment b s (emptyTrace b s) v else
    ∃ u w, Segment b s (firstTrace b s) u ∧
      GSAlloc.ARM64.Segment (b-272) u (allocTrace b s q) w ∧ Segment b w (middleTrace b s q) v) ∧
    Segment b v (endTrace b s) t

end Libp2p.StreamQueue.ARM64
