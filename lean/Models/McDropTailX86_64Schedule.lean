import Models.McDropTailX86_64Contract
namespace Libp2p.McDropTail.X86_64
open X86
open TopicGet.Scan.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation Within)


def emptyTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b,4,none,none⟩,
   ⟨b+4,7,some (count (ptr s),8),none⟩,
   ⟨b+11,3,none,none⟩,
   ⟨b+14,2,none,none⟩]
def firstTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b,4,none,none⟩,
   ⟨b+4,7,some (count (ptr s),8),none⟩,
   ⟨b+11,3,none,none⟩,
   ⟨b+14,2,none,none⟩,
   ⟨b+16,5,none,some (frame s+32,8)⟩,
   ⟨b+21,5,none,some (frame s+40,8)⟩,
   ⟨b+26,5,none,some (slot s,8)⟩]
def middleTrace (b : Word) (s : Cpu) (q : Request) : List Observation :=
  [⟨b+31,5,some (frame s+32,8),none⟩,
   ⟨b+36,5,some (frame s+40,8),none⟩,
   ⟨b+41,4,some (arg s+32,8),none⟩,
   ⟨b+45,9,none,some (flag (ptr s) q,8)⟩,
   ⟨b+54,7,some (count (ptr s),8),none⟩,
   ⟨b+61,3,none,none⟩,
   ⟨b+64,7,none,some (count (ptr s),8)⟩,
   ⟨b+71,7,some (ptr s+1392,8),none⟩,
   ⟨b+78,3,none,none⟩,
   ⟨b+81,7,some (ptr s+1408,8),none⟩,
   ⟨b+88,4,none,none⟩,
   ⟨b+92,5,none,some (slot s,8)⟩]
def lastTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+97,4,none,none⟩,
   ⟨b+101,1,some (s.regs.rsp,8),none⟩]

def freeTrace (b : Word) (s : Cpu) (q : Request) :=
  HeapFree.X86_64.path (b-50816) (ptr s) (arg s) (slot s) q.heap
def delTrace (b : Word) (s : Cpu) (q : Request) :=
  IdxDel.X86_64.publicTrace (b-1744) (cells (ptr s) q) (arg s+8) (table (ptr s) q) (slot s) q.del
def events (b : Word) (s : Cpu) (q : Request) :=
  (if q.used = 0 then emptyTrace b s else firstTrace b s ++ freeTrace b s q ++
    middleTrace b s q ++ delTrace b s q) ++ lastTrace b s

def Run (r : Rights) (b : Word) (s t : Cpu) (q : Request) :=
  ∃ v, (if q.used = 0 then Segment r b s (emptyTrace b s) v else
    ∃ x y z, Segment r b s (firstTrace b s) x ∧
      HeapFree.X86_64.Segment (heapRights r) (b-50816) x (freeTrace b s q) y ∧
      Segment r b y (middleTrace b s q) z ∧
      IdxDel.X86_64.Segment r (b-1744) z (delTrace b s q) v) ∧
    Segment r b v (lastTrace b s) t

end Libp2p.McDropTail.X86_64
