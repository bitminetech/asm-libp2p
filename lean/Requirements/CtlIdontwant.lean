import Reference.CtlIdontwant
import Requirements.PbNext

namespace Libp2p.CtlIdontwant
open PbNext

instance : Coe Request PbNext.Request := ⟨Request.toRequest⟩

def Inputs (byte : Word → Byte) (load : Word → Word) (src io : Word) (q : Request) :=
  load io = word q.offset ∧ load (io+8) = word q.input.length ∧
  ∀ n, n < q.input.length → byte (source q src + word n) = byteAt q n

inductive Decision where
  | absent
  | skip
  | take (o : Response) (head : Word) (stop : Bool)

structure Round where
  labels : List Label
  decision : Decision

def Slice (q : Request) (o : Response) := o.value.toNat + o.length.toNat ≤ q.input.length

inductive Search (q : Request) : Nat → Stage → Word → Word → List Round → List Response → Prop
  | done {n f ls j o left head} (path : Path q n f ls j (.report o)) (bound : ls.length ≤ 23)
      (stop : o.found ≠ 1) : Search q n f left head [⟨ls,.absent⟩] []
  | skip {n f ls j o left head xs os} (path : Path q n f ls j (.report o)) (bound : ls.length ≤ 23)
      (ok : o.found = 1) (other : o.key ≠ 10) (valid : Fits q o.next.toNat)
      (rest : Search q o.next.toNat (.scan 0 0 0) left head xs os) :
      Search q n f left head (⟨ls,.skip⟩::xs) os
  | last {n f ls j o left head} (path : Path q n f ls j (.report o)) (bound : ls.length ≤ 23)
      (ok : o.found = 1) (hit : o.key = 10) (slice : Slice q o) (stop : left-1 = 0) :
      Search q n f left head [⟨ls,.take o head true⟩] [o]
  | more {n f ls j o left head xs os} (path : Path q n f ls j (.report o)) (bound : ls.length ≤ 23)
      (ok : o.found = 1) (hit : o.key = 10) (slice : Slice q o) (again : left-1 ≠ 0)
      (valid : Fits q o.next.toNat)
      (rest : Search q o.next.toNat (.scan 0 0 0) (left-1) (nextHead q head o) xs os) :
      Search q n f left head (⟨ls,.take o head false⟩::xs) (o::os)

def Schedule (q : Request) (xs : List Round) :=
  if heard q ∧ q.budget ≠ 0 then
    Search q 0 .initial q.budget q.head xs (selected q) ∧ xs.length ≤ q.input.length + 1
  else xs = []

end Libp2p.CtlIdontwant
