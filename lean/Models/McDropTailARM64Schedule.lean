import Models.McDropTailARM64Contract
namespace Libp2p.McDropTail.ARM64
open Arm64
open PeerRelease.ARM64 (Access Observation Contains)
open VarintLength.ARM64 (ambient)


def startTrace (b : Word) (s : State) : List Observation :=
  [(b,[.write (frame s) 8,.write (frame s+8) 8]),(b+4,[]),
    (b+8,[.read (count (ptr s)) 8]),(b+12,[])]
def emptyTrace (b : Word) (s : State) := startTrace b s ++ [(b+16,[]),(b+20,[])]
def firstTrace (b : Word) (s : State) :=
  startTrace b s ++ [(b+24,[.write (frame s+16) 8,.write (frame s+24) 8]),(b+28,[])]
def middleTrace (b : Word) (s : State) (q : Request) : List Observation :=
  [(b+32,[.read (frame s+16) 8,.read (frame s+24) 8]),(b+36,[.read (arg s+32) 8]),
   (b+40,[]),(b+44,[.write (flag (ptr s) q) 8]),(b+48,[.read (count (ptr s)) 8]),
   (b+52,[]),(b+56,[.write (count (ptr s)) 8]),(b+60,[.read (ptr s+1392) 8]),
   (b+64,[]),(b+68,[.read (ptr s+1408) 8]),(b+72,[]),(b+76,[]),(b+80,[])]
def lastTrace (b : Word) (s : State) : List Observation :=
  [(b+84,[.read (frame s) 8,.read (frame s+8) 8]),(b+88,[])]

def freeTrace (b : Word) (s : State) (q : Request) :=
  HeapFree.ARM64.path (b-49296) (ptr s) (arg s) q.heap
def delTrace (b : Word) (s : State) (q : Request) :=
  IdxDel.ARM64.publicTrace (b-1776) (cells (ptr s) q) (arg s+8) (table (ptr s) q) 0 q.del
def events (b : Word) (s : State) (q : Request) :=
  (if q.used = 0 then emptyTrace b s else firstTrace b s ++ freeTrace b s q ++
    middleTrace b s q ++ delTrace b s q) ++ lastTrace b s

def Run (b : Word) (s t : State) (q : Request) :=
  ∃ v, (if q.used = 0 then Segment b s (emptyTrace b s) v else
    ∃ x y z, Segment b s (firstTrace b s) x ∧
      HeapFree.ARM64.Segment (b-49296) x (freeTrace b s q) y ∧
      Segment b y (middleTrace b s q) z ∧
      IdxDel.ARM64.Segment (b-1776) z (delTrace b s q) v) ∧
    Segment b v (lastTrace b s) t

end Libp2p.McDropTail.ARM64
