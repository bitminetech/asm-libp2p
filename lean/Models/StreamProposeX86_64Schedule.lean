import Models.StreamProposeX86_64Contract
namespace Libp2p.StreamPropose.X86_64
open X86
open TopicGet.Scan.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation Within)



def firstTrace (b : Word) (s : Cpu) (q : Request) : List Observation :=
  [⟨b,4,none,none⟩,
   ⟨b+4,3,some (arg s,8),none⟩,
   ⟨b+7,5,none,some (frame s+32,8)⟩,
   ⟨b+12,5,none,some (frame s+40,8)⟩,
   ⟨b+17,3,none,none⟩,
   ⟨b+20,7,some (ptr s+word q.stream+288,8),none⟩,
   ⟨b+27,3,none,none⟩,
   ⟨b+30,2,none,none⟩,
   ⟨b+32,7,none,none⟩,
   ⟨b+39,7,none,none⟩,
   ⟨b+46,5,none,none⟩,
   ⟨b+51,5,none,some (slot s,8)⟩]

def appTrace (b : Word) (s : Cpu) (q : Request) : List Observation :=
  [⟨b,4,none,none⟩,
   ⟨b+4,3,some (arg s,8),none⟩,
   ⟨b+7,5,none,some (frame s+32,8)⟩,
   ⟨b+12,5,none,some (frame s+40,8)⟩,
   ⟨b+17,3,none,none⟩,
   ⟨b+20,7,some (ptr s+word q.stream+288,8),none⟩,
   ⟨b+27,3,none,none⟩,
   ⟨b+30,2,none,none⟩,
   ⟨b+87,7,some (ptr s+word q.stream+304,8),none⟩,
   ⟨b+94,7,none,none⟩,
   ⟨b+101,3,none,none⟩,
   ⟨b+104,5,none,some (frame s+48,8)⟩,
   ⟨b+109,5,none,none⟩,
   ⟨b+114,5,none,some (slot s,8)⟩]

def middleTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+56,5,some (frame s+32,8),none⟩,
   ⟨b+61,9,none,some (frame s+48,8)⟩,
   ⟨b+70,5,none,none⟩,
   ⟨b+75,5,none,none⟩,
   ⟨b+80,5,none,some (slot s,8)⟩]

def endTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+119,4,none,none⟩,
   ⟨b+123,1,some (s.regs.rsp,8),none⟩]

def resumeTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+85,2,none,none⟩,
   ⟨b+119,4,none,none⟩,
   ⟨b+123,1,some (s.regs.rsp,8),none⟩]

def GPath (r : Rights) (b : Word) (s x y z w t : Cpu) (q : Request) :=
  Segment r b s (firstTrace b s q) x ∧
  GsProposal.X86_64.Run (b-880) x y ∧
  Segment r b y (middleTrace b s) z ∧
  StreamMsOut.X86_64.Run r (b-528) z w q.gossip ∧
  Segment r b w (resumeTrace b s) t

def APath (r : Rights) (b : Word) (s z w t : Cpu) (q : Request) :=
  Segment r b s (appTrace b s q) z ∧
  StreamMsProto.X86_64.Run r (b-400) z w q.app ∧
  Segment r b w (endTrace b s) t

def Run (r : Rights) (b : Word) (s t : Cpu) (q : Request) :=
  if q.proposals = 0 then ∃ x y z w, GPath r b s x y z w t q
  else ∃ z w, APath r b s z w t q

def Bounded (r : Rights) (b : Word) (s t : Cpu) (q : Request) :=
  if q.proposals = 0 then ∀ x y z w, GPath r b s x y z w t q →
    ∀ i j l m, StreamMsOut.X86_64.Path r (b-528) z i j l m w q.gossip →
      (firstTrace b s q).length + (GsProposal.X86_64.callTrace (b-880) x).length +
        (middleTrace b s).length + StreamMsOut.X86_64.steps (b-528) z i l q.gossip +
        (resumeTrace b s).length ≤ 4600
  else ∀ z w, APath r b s z w t q →
    ∀ i j l m, StreamMsProto.X86_64.Path r (b-400) z i j l m w q.app →
      (appTrace b s q).length + StreamMsProto.X86_64.steps (b-400) z i l q.app +
        (endTrace b s).length ≤ 4600

def SameTrace (r : Rights) (b : Word) (s t : Cpu) (q v : Request) :=
  if q.proposals = 0 then
    (firstTrace b s q,middleTrace b s,resumeTrace b s) =
      (firstTrace b t v,middleTrace b t,resumeTrace b t) ∧
    ∃ x y z w u x' y' z' w' u', GPath r b s x y z w u q ∧ GPath r b t x' y' z' w' u' v ∧
      GsProposal.X86_64.callTrace (b-880) x = GsProposal.X86_64.callTrace (b-880) x' ∧
      ∃ i j l m i' j' l' m', StreamMsOut.X86_64.Path r (b-528) z i j l m w q.gossip ∧
        StreamMsOut.X86_64.Path r (b-528) z' i' j' l' m' w' v.gossip ∧
        StreamMsOut.X86_64.events (b-528) z i l q.gossip = StreamMsOut.X86_64.events (b-528) z' i' l' v.gossip
  else (appTrace b s q,endTrace b s) = (appTrace b t v,endTrace b t) ∧
    ∃ z w u z' w' u', APath r b s z w u q ∧ APath r b t z' w' u' v ∧
      ∃ i j l m i' j' l' m', StreamMsProto.X86_64.Path r (b-400) z i j l m w q.app ∧
        StreamMsProto.X86_64.Path r (b-400) z' i' j' l' m' w' v.app ∧
        StreamMsProto.X86_64.events (b-400) z i l q.app = StreamMsProto.X86_64.events (b-400) z' i' l' v.app

end Libp2p.StreamPropose.X86_64
