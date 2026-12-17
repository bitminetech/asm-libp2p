import Reference.FieldBytes
import Requirements.PbNext

namespace Libp2p.FieldBytes
open PbNext

instance : Coe Request PbNext.Request := ⟨Request.toRequest⟩

def Inputs (byte : Word → Byte) (load : Word → Word) (src io : Word) (q : Request) :=
  load io = word q.offset ∧ load (io+8) = word q.input.length ∧
  ∀ n, n < q.input.length → byte (source q src + word n) = byteAt q n

def layout {M : Type} (write : M → Word → Word → M) (m : M) (io : Word) (r : Slice) :=
  write (write m io r.start) (io+8) r.length

def ResultValid (q : Request) :=
  (reference q).start.toNat + (reference q).length.toNat ≤ q.input.length ∧
    ((reference q).start = 0 → (reference q).length = 0)

inductive Decision where
  | absent | skipScalar | skipBytes | hit
  deriving DecidableEq

structure Round where
  labels : List Label
  decision : Decision

inductive Selection (q : Request) (r : Response) : Decision → Option Slice → Prop
  | absent (rejected : r.found ≠ 1) : Selection q r .absent (some noneFound)
  | skipScalar (ok : r.found = 1) (scalar : r.key &&& 7 ≠ 2) :
      Selection q r .skipScalar none
  | skipBytes (ok : r.found = 1) (bytes : r.key &&& 7 = 2)
      (other : r.key >>> 3 ≠ q.wanted) : Selection q r .skipBytes none
  | hit (ok : r.found = 1) (bytes : r.key &&& 7 = 2)
      (wanted : r.key >>> 3 = q.wanted) : Selection q r .hit (some ⟨r.value,r.length⟩)

inductive Search (q : Request)  : Nat → Stage → List Round → Slice → Prop
  | done {n f ls j r d v} (path : Path q n f ls j (.report r)) (bound : ls.length ≤ 23)
      (select : Selection q r d (some v)) : Search q n f [⟨ls,d⟩] v
  | more {n f ls j r d xs v} (path : Path q n f ls j (.report r)) (bound : ls.length ≤ 23)
      (select : Selection q r d none) (valid : Fits q r.next.toNat)
      (rest : Search q r.next.toNat (.scan 0 0 0) xs v) : Search q n f (⟨ls,d⟩::xs) v

def Schedule (q : Request) (xs : List Round) :=
  Search q 0 .initial xs (reference q) ∧ xs.length ≤ q.input.length + 1

end Libp2p.FieldBytes
