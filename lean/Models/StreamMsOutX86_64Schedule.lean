import Models.StreamMsOutX86_64Contract
namespace Libp2p.StreamMsOut.X86_64
open X86
open TopicGet.Scan.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation Within)



def firstTrace (b : Word) (s : Cpu) (_q : Request) : List Observation :=
  [⟨b,7,none,none⟩,
   ⟨b+7,3,some (arg s,8),none⟩,
   ⟨b+10,5,none,some (frame s+32,8)⟩,
   ⟨b+15,5,none,some (frame s+40,8)⟩,
   ⟨b+20,4,some (arg s+8,8),none⟩,
   ⟨b+24,5,none,some (frame s+48,8)⟩,
   ⟨b+29,9,none,some (frame s+56,8)⟩,
   ⟨b+38,3,none,none⟩,
   ⟨b+41,5,none,none⟩,
   ⟨b+46,5,none,none⟩,
   ⟨b+51,5,none,some (slot s,8)⟩]

def middleTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+56,5,some (frame s+32,8),none⟩,
   ⟨b+61,5,some (frame s+40,8),none⟩,
   ⟨b+66,5,some (frame s+64,8),none⟩,
   ⟨b+71,9,none,some (frame s+48,8)⟩,
   ⟨b+80,5,none,some (frame s+56,8)⟩,
   ⟨b+85,5,none,some (frame s+64,8)⟩,
   ⟨b+90,5,none,none⟩,
   ⟨b+95,5,none,none⟩,
   ⟨b+100,5,none,some (slot s,8)⟩]

def endTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+105,7,none,none⟩,
   ⟨b+112,1,some (s.regs.rsp,8),none⟩]

def Path (r : Rights) (b : Word) (s x y z w t : Cpu) (q : Request) :=
  Segment r b s (firstTrace b s q) x ∧
  MsPut.X86_64.Run (encodeRights r) (b-10096) x y q.slice ∧
  Segment r b y (middleTrace b s) z ∧
  StreamQueue.X86_64.Run r (b+73024) z w q.queue ∧
  Segment r b w (endTrace b s) t

def Run (r : Rights) (b : Word) (s t : Cpu) (q : Request) := ∃ x y z w, Path r b s x y z w t q

def events (b : Word) (s x z : Cpu) (q : Request) :=
  (firstTrace b s q, MsPut.X86_64.events (b-10096) x q.slice, middleTrace b s,
   StreamQueue.X86_64.events (b+73024) z q.queue, endTrace b s)

def steps (b : Word) (s x z : Cpu) (q : Request) :=
  (firstTrace b s q).length + (MsPut.X86_64.events (b-10096) x q.slice).length +
    (middleTrace b s).length + (StreamQueue.X86_64.events (b+73024) z q.queue).length + (endTrace b s).length

end Libp2p.StreamMsOut.X86_64
