import Models.StreamMsProtoX86_64Contract
namespace Libp2p.StreamMsProto.X86_64
open X86
open TopicGet.Scan.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation Within)



def firstTrace (b : Word) (s : Cpu) (q : Request) : List Observation :=
  [⟨b,7,none,none⟩,
   ⟨b+7,3,some (arg s,8),none⟩,
   ⟨b+10,5,none,some (frame s+32,8)⟩,
   ⟨b+15,5,none,some (frame s+40,8)⟩,
   ⟨b+20,4,some (arg s+8,8),none⟩,
   ⟨b+24,3,none,none⟩,
   ⟨b+27,3,some (ptr s+word q.entry,8),none⟩,
   ⟨b+30,5,none,some (frame s+48,8)⟩,
   ⟨b+35,9,none,some (frame s+56,8)⟩,
   ⟨b+44,4,none,none⟩,
   ⟨b+48,5,none,none⟩,
   ⟨b+53,5,none,none⟩,
   ⟨b+58,5,none,some (slot s,8)⟩]

def middleTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+63,5,some (frame s+32,8),none⟩,
   ⟨b+68,5,some (frame s+40,8),none⟩,
   ⟨b+73,5,some (frame s+64,8),none⟩,
   ⟨b+78,9,none,some (frame s+48,8)⟩,
   ⟨b+87,5,none,some (frame s+56,8)⟩,
   ⟨b+92,5,none,some (frame s+64,8)⟩,
   ⟨b+97,5,none,none⟩,
   ⟨b+102,5,none,none⟩,
   ⟨b+107,5,none,some (slot s,8)⟩]

def endTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+112,7,none,none⟩,
   ⟨b+119,1,some (s.regs.rsp,8),none⟩]

def Path (r : Rights) (b : Word) (s x y z w t : Cpu) (q : Request) :=
  Segment r b s (firstTrace b s q) x ∧
  MsProtoPut.X86_64.Run (encodeRights r) (b-9792) x y q.slice ∧
  Segment r b y (middleTrace b s) z ∧
  StreamQueue.X86_64.Run r (b+72896) z w q.queue ∧
  Segment r b w (endTrace b s) t

def Run (r : Rights) (b : Word) (s t : Cpu) (q : Request) := ∃ x y z w, Path r b s x y z w t q

def events (b : Word) (s x z : Cpu) (q : Request) :=
  (firstTrace b s q, MsProtoPut.X86_64.events (b-9792) x q.slice, middleTrace b s,
   StreamQueue.X86_64.events (b+72896) z q.queue, endTrace b s)

def steps (b : Word) (s x z : Cpu) (q : Request) :=
  (firstTrace b s q).length + (MsProtoPut.X86_64.events (b-9792) x q.slice).length +
    (middleTrace b s).length + (StreamQueue.X86_64.events (b+72896) z q.queue).length + (endTrace b s).length

end Libp2p.StreamMsProto.X86_64
