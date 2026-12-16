import Models.StreamQueueX86_64Contract
namespace Libp2p.StreamQueue.X86_64
open X86
open TopicGet.Scan.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation Within)



def copyTrace (step : Word → Word → List Observation) (a d : Word) : Nat → List Observation
  | 0 => []
  | n+1 => step a d ++ copyTrace step (a+1) (d+1) n

def startTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b,4,none,none⟩,
   ⟨b+4,4,some (arg s+8,8),none⟩,
   ⟨b+8,3,none,none⟩,
   ⟨b+11,2,none,none⟩]
def saveTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+13,5,none,some (frame s+32,8)⟩,
   ⟨b+18,5,none,some (frame s+40,8)⟩,
   ⟨b+23,5,none,some (frame s+48,8)⟩,
   ⟨b+28,5,none,some (slot s,8)⟩]
def checkTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+33,5,some (frame s+32,8),none⟩,
   ⟨b+38,5,some (frame s+40,8),none⟩,
   ⟨b+43,5,some (frame s+48,8),none⟩,
   ⟨b+48,3,some (arg s,8),none⟩,
   ⟨b+51,3,none,none⟩,
   ⟨b+54,2,none,none⟩]
def inspectTrace (b : Word) (s : Cpu) (q : Request) : List Observation :=
  [⟨b+56,4,some (arg s+16,8),none⟩,
   ⟨b+60,3,none,none⟩,
   ⟨b+63,4,some (arg s+8,8),none⟩,
   ⟨b+67,4,some (StreamQueue.slot (ptr s) q+96,8),none⟩,
   ⟨b+71,4,some (StreamQueue.slot (ptr s) q+104,8),none⟩,
   ⟨b+75,4,none,none⟩,
   ⟨b+79,2,none,none⟩]
def headTrace (b : Word) (s : Cpu) (q : Request) : List Observation :=
  [⟨b+81,4,none,some (StreamQueue.slot (ptr s) q+88,8)⟩,
   ⟨b+85,2,none,none⟩]
def tailTrace (b : Word) (s : Cpu) (t : Nat) : List Observation :=
  [⟨b+87,3,none,none⟩,
   ⟨b+90,3,none,some (ptr s+word t,8)⟩]
def commitTrace (b : Word) (s : Cpu) (q : Request) : List Observation :=
  [⟨b+93,4,none,some (StreamQueue.slot (ptr s) q+96,8)⟩,
   ⟨b+97,3,none,none⟩,
   ⟨b+100,4,none,some (StreamQueue.slot (ptr s) q+104,8)⟩,
   ⟨b+104,3,none,none⟩,
   ⟨b+107,4,none,none⟩]
def copyStep (b : Word) (a d : Word) : List Observation :=
  [⟨b+111,3,some (a,1),none⟩,
   ⟨b+114,3,none,some (d,1)⟩,
   ⟨b+117,4,none,none⟩,
   ⟨b+121,4,none,none⟩,
   ⟨b+125,4,none,none⟩,
   ⟨b+129,2,none,none⟩]
def okTrace (b : Word) : List Observation :=
  [⟨b+131,5,none,none⟩,
   ⟨b+136,2,none,none⟩]
def failTrace (b : Word) : List Observation :=
  [⟨b+138,5,none,none⟩]
def endTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+143,4,none,none⟩,
   ⟨b+147,1,some (s.regs.rsp,8),none⟩]

def allocTrace (b : Word) (s : Cpu) (q : Request) :=
  GSAlloc.X86_64.events (b-272) {s with regs := {s.regs with rsp := slot s}} q.heap
def firstTrace (b : Word) (s : Cpu) :=
  startTrace b s ++ saveTrace b s
def emptyTrace (b : Word) (s : Cpu) :=
  startTrace b s ++ okTrace b
def attachTrace (b : Word) (s : Cpu) (q : Request) :=
  match q.tail with
  | none => headTrace b s q
  | some t => tailTrace b s t
def bodyTrace (b : Word) (s : Cpu) (q : Request) :=
  copyTrace (copyStep b) (src s) (dst (ptr s) q) q.count
def middleTrace (b : Word) (s : Cpu) (q : Request) :=
  checkTrace b s ++
    (if q.offset = 0 then failTrace b else
      inspectTrace b s q ++ attachTrace b s q ++ commitTrace b s q ++
        bodyTrace b s q ++ okTrace b)
def events (b : Word) (s : Cpu) (q : Request) :=
  (if q.count = 0 then emptyTrace b s else
    firstTrace b s ++ allocTrace b s q ++ middleTrace b s q) ++ endTrace b s

def Run (r : Rights) (b : Word) (s t : Cpu) (q : Request) :=
  ∃ v, (if q.count = 0 then Segment r b s (emptyTrace b s) v else
    ∃ u w, Segment r b s (firstTrace b s) u ∧
      GSAlloc.X86_64.Segment (heapRights r) (b-272) u (allocTrace b s q) w ∧ Segment r b w (middleTrace b s q) v) ∧
    Segment r b v (endTrace b s) t

end Libp2p.StreamQueue.X86_64
