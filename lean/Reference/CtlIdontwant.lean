import Reference.FieldBytes
import Reference.DwRing

namespace Libp2p.CtlIdontwant
open PbNext

structure Request extends PbNext.Request where
  slots : Word
  maxMessages : Word
  budget : Word
  heartbeat : Word
  head : Word
  count : Word

def decoder (q : Request) : FieldBytes.Request := ⟨q.toRequest,0⟩
def readField (q : Request) := FieldBytes.readField (decoder q)
def heard (q : Request) := q.slots ≠ 0 ∧ q.count < q.maxMessages
instance (q : Request) : Decidable (heard q) := by unfold heard; infer_instance

/-- Collect bytes fields numbered one up to the ID budget or the first
malformed field. Invalid ID lengths also consume one position. -/
def ids (q : Request) : Nat → Nat → Word → List Response
  | 0, _, _ => []
  | fuel+1, n, left =>
    if left = 0 then [] else
    let o := readField q n
    if o.found = 1 then
      if o.key = 10 then o :: ids q fuel o.next.toNat (left-1)
      else ids q fuel o.next.toNat left
    else []

def selected (q : Request) := ids q (q.input.length+1) 0 q.budget
def usable (o : Response) := 1 ≤ o.length.toNat ∧ o.length.toNat ≤ 32
instance (o : Response) : Decidable (usable o) := by unfold usable; infer_instance
def bump (q : Request) (head : Word) := if head+1 = q.slots then 0 else head+1
def nextHead (q : Request) (head : Word) (o : Response) := if usable o then bump q head else head
def entry (ring head : Word) := head*48 + ring

variable {M : Type}
def bytes (q : Request) (put : M → Word → BitVec 8 → M) :
    Nat → Word → Word → M → M
  | 0, _, _, m => m
  | len+1, src, dst, m =>
    bytes q put len (src+1) (dst+1) (put m dst (q.input[src.toNat]?.getD 0).toBitVec)

def insert (q : Request) (write : M → Word → Word → M) (put : M → Word → BitVec 8 → M)
    (io ring head : Word) (o : Response) (m : M) :=
  let p := entry ring head
  let m := write m (io+48) (bump q head)
  let m := write (write m p q.heartbeat) (p+8) o.length
  bytes q put o.length.toNat o.value (p+16) m

def applyIDs (q : Request) (write : M → Word → Word → M) (put : M → Word → BitVec 8 → M)
    (io ring : Word) : List Response → Word → Word → M → M
  | [], _, _, m => m
  | o::os, left, head, m =>
    let m := write m (io+32) (left-1)
    let m := if usable o then insert q write put io ring head o m else m
    applyIDs q write put io ring os (left-1) (nextHead q head o) m

def reference (write : M → Word → Word → M) (put : M → Word → BitVec 8 → M)
    (io ring : Word) (q : Request) (m : M) :=
  if heard q then applyIDs q write put io ring (selected q) q.budget q.head
    (write m (io+56) (q.count+1)) else m

end Libp2p.CtlIdontwant
