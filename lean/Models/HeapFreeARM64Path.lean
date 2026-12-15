import Models.HeapFreeARM64Contract

namespace Libp2p.HeapFree.ARM64
open Arm64
open PeerRelease.ARM64 (Observation)

def enter (b : Word) (input : Word) : List Observation :=
  [(b+0,[.read (input) 8]),(b+4,[])]

def prepare (b : Word) (p : Word) (q : Request) (k : Block) : List Observation :=
  [(b+8,[.read (p+word 1464) 8]),(b+12,[]),(b+16,[]),(b+20,[]),
   (b+24,[]),(b+28,[.read (p+word (q.start+k.pos)) 8]),(b+32,[]),(b+36,[]),
   (b+40,[.read (p+word usage) 8]),(b+44,[]),(b+48,[.write (p+word usage) 8]),(b+52,[.read (p+word 1472) 8]),
   (b+56,[]),(b+60,[]),(b+64,[])]

def top (b : Word) : List Observation :=
  [(b+68,[]),(b+72,[]),(b+76,[])]

def probe (b : Word) (p : Word) (q : Request) (k : Block) : List Observation :=
  [(b+80,[]),(b+84,[]),(b+88,[.read (p+word (q.start+k.buddy)) 8]),(b+92,[]),
   (b+96,[])]

def detach (b : Word) (p : Word) (q : Request) (k : Block) : List Observation :=
  [(b+100,[.read (p+word (q.start+k.buddy+8)) 8]),(b+104,[.read (p+word (q.start+k.buddy+16)) 8]),(b+108,[.write (p+word (q.start+k.buddy)) 8]),(b+112,[]),
   (b+116,[])]

def promote (b : Word) : List Observation :=
  [(b+152,[]),(b+156,[]),(b+160,[]),(b+164,[]),
   (b+168,[]),(b+172,[])]

def prepend (b : Word) (p : Word) (q : Request) (k : Block) : List Observation :=
  [(b+176,[]),(b+180,[.read (p+word (head k.order)) 8]),(b+184,[.write (p+word (q.start+k.pos)) 8]),(b+188,[.write (p+word (q.start+k.pos+8)) 8]),
   (b+192,[]),(b+196,[.write (p+word (q.start+k.pos+16)) 8]),(b+200,[]),(b+204,[])]

def leave (b : Word) : List Observation :=
  [(b+220,[]),(b+224,[])]


def adjust (b p : Word) (q : Request) (k : Block) : List Observation :=
  (match q.prev k.buddy with
   | none => [(b+132,[.write (p+word (head k.order)) 8])]
   | some x => [(b+120,[]),(b+124,[.write (p+word (q.start+x+8)) 8]),(b+128,[])]) ++
  [(b+136,[]),(b+140,[])] ++
  match q.next k.buddy with
  | none => []
  | some x => [(b+144,[]),(b+148,[.write (p+word (q.start+x+16)) 8])]

def attach (b p : Word) (q : Request) (k : Block) : List Observation :=
  (match q.first k.order with
   | none => []
   | some x => [(b+208,[]),(b+212,[.write (p+word (q.start+x+16)) 8])]) ++ [(b+216,[.write (p+word (head k.order)) 8])]

def walk (b p : Word) (q : Request) : Chain → List Observation
  | .stop k => top b ++ (if k.order = q.top then [] else probe b p q k) ++
      prepend b p q k ++ attach b p q k
  | .join k rest => top b ++ probe b p q k ++ detach b p q k ++ adjust b p q k ++
      promote b ++ walk b p q rest

def path (b p input : Word) (q : Request) :=
  enter b input ++ (match q.block with
    | none => []
    | some k => prepare b p q k ++ walk b p q (chain q k)) ++ leave b

def events (b : Word) (s : State) (q : Request) := path b (ptr s) (arg s) q

def Run (b : Word) (s t : State) (q : Request) := Segment b s (events b s q) t

end Libp2p.HeapFree.ARM64
