import Models.StreamProposeARM64Contract
namespace Libp2p.StreamPropose.ARM64
open Arm64
open PeerRelease.ARM64 (Access Observation Contains)
open VarintLength.ARM64 (ambient)



def firstTrace (b : Word) (s : State) (q : Request) : List Observation :=
  [(b,[.write (frame s) 8,.write (frame s+8) 8]),
   (b+4,[]),
   (b+8,[.read (arg s) 8]),
   (b+12,[.write (frame s+16) 8,.write (frame s+24) 8]),
   (b+16,[]),
   (b+20,[.read (ptr s+word q.stream+288) 8]),
   (b+24,[]),
   (b+28,[]),
   (b+32,[]),
   (b+36,[]),
   (b+40,[])]

def appTrace (b : Word) (s : State) (q : Request) : List Observation :=
  [(b,[.write (frame s) 8,.write (frame s+8) 8]),
   (b+4,[]),
   (b+8,[.read (arg s) 8]),
   (b+12,[.write (frame s+16) 8,.write (frame s+24) 8]),
   (b+16,[]),
   (b+20,[.read (ptr s+word q.stream+288) 8]),
   (b+24,[]),
   (b+72,[.read (ptr s+word q.stream+304) 8]),
   (b+76,[]),
   (b+80,[]),
   (b+84,[.write (frame s+32) 8]),
   (b+88,[]),
   (b+92,[])]

def middleTrace (b : Word) (s : State) : List Observation :=
  [(b+44,[.read (frame s+16) 8]),
   (b+48,[]),
   (b+52,[.write (frame s+32) 8]),
   (b+56,[]),
   (b+60,[]),
   (b+64,[])]

def endTrace (b : Word) (s : State) : List Observation :=
  [(b+96,[.read (frame s) 8,.read (frame s+8) 8]),
   (b+100,[])]

def resumeTrace (b : Word) (s : State) : List Observation :=
  [(b+68,[]),
   (b+96,[.read (frame s) 8,.read (frame s+8) 8]),
   (b+100,[])]

def GPath (b : Word) (s x y z w t : State) (q : Request) :=
  Segment b s (firstTrace b s q) x ∧
  GsProposal.ARM64.Run (b+928) x y ∧
  Segment b y (middleTrace b s) z ∧
  StreamMsOut.ARM64.Run (b+448) z w q.gossip ∧
  Segment b w (resumeTrace b s) t

def APath (b : Word) (s z w t : State) (q : Request) :=
  Segment b s (appTrace b s q) z ∧
  StreamMsProto.ARM64.Run (b+528) z w q.app ∧
  Segment b w (endTrace b s) t

def Run (b : Word) (s t : State) (q : Request) :=
  if q.proposals = 0 then ∃ x y z w, GPath b s x y z w t q
  else ∃ z w, APath b s z w t q

def Bounded (b : Word) (s t : State) (q : Request) :=
  if q.proposals = 0 then ∀ x y z w, GPath b s x y z w t q →
    ∀ i j l m, StreamMsOut.ARM64.Path (b+448) z i j l m w q.gossip →
      (firstTrace b s q).length + (GsProposal.ARM64.callTrace (b+928) x).length +
        (middleTrace b s).length + StreamMsOut.ARM64.steps (b+448) z i l q.gossip +
        (resumeTrace b s).length ≤ 4600
  else ∀ z w, APath b s z w t q →
    ∀ i j l m, StreamMsProto.ARM64.Path (b+528) z i j l m w q.app →
      (appTrace b s q).length + StreamMsProto.ARM64.steps (b+528) z i l q.app +
        (endTrace b s).length ≤ 4600

def SameTrace (b : Word) (s t : State) (q v : Request) :=
  if q.proposals = 0 then
    (firstTrace b s q,middleTrace b s,resumeTrace b s) =
      (firstTrace b t v,middleTrace b t,resumeTrace b t) ∧
    ∃ x y z w u x' y' z' w' u', GPath b s x y z w u q ∧ GPath b t x' y' z' w' u' v ∧
      GsProposal.ARM64.callTrace (b+928) x = GsProposal.ARM64.callTrace (b+928) x' ∧
      ∃ i j l m i' j' l' m', StreamMsOut.ARM64.Path (b+448) z i j l m w q.gossip ∧
        StreamMsOut.ARM64.Path (b+448) z' i' j' l' m' w' v.gossip ∧
        StreamMsOut.ARM64.events (b+448) z i l q.gossip = StreamMsOut.ARM64.events (b+448) z' i' l' v.gossip
  else (appTrace b s q,endTrace b s) = (appTrace b t v,endTrace b t) ∧
    ∃ z w u z' w' u', APath b s z w u q ∧ APath b t z' w' u' v ∧
      ∃ i j l m i' j' l' m', StreamMsProto.ARM64.Path (b+528) z i j l m w q.app ∧
        StreamMsProto.ARM64.Path (b+528) z' i' j' l' m' w' v.app ∧
        StreamMsProto.ARM64.events (b+528) z i l q.app = StreamMsProto.ARM64.events (b+528) z' i' l' v.app

end Libp2p.StreamPropose.ARM64
