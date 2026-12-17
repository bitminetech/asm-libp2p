import Reference.CtlExtensions
import Requirements.PbNext

namespace Libp2p.CtlExtensions
open PbNext

instance : Coe Request PbNext.Request := ⟨Request.toRequest⟩

def Inputs (byte : Word → Byte) (load : Word → Word) (src io : Word) (q : Request) :=
  load io = word q.offset ∧ load (io+8) = word q.input.length ∧
  ∀ n, n < q.input.length → byte (source q src + word n) = byteAt q n

inductive Decision where
  | absent | skip | remember
  deriving DecidableEq

structure Round where
  labels : List Label
  decision : Decision

inductive Selection (r : Response) (previous : Word) : Decision → Option Word → Prop
  | absent (stop : r.found ≠ 1) : Selection r previous .absent none
  | skip (ok : r.found = 1) (other : r.key ≠ 80) : Selection r previous .skip (some previous)
  | remember (ok : r.found = 1) (hit : r.key = 80) : Selection r previous .remember (some r.value)

inductive Search (q : Request) : Nat → Stage → Word → List Round → Word → Prop
  | done {n f ls j r prev} (path : Path q n f ls j (.report r)) (bound : ls.length ≤ 23)
      (select : Selection r prev .absent none) : Search q n f prev [⟨ls,.absent⟩] prev
  | more {n f ls j r d xs prev next value} (path : Path q n f ls j (.report r)) (bound : ls.length ≤ 23)
      (select : Selection r prev d (some next)) (valid : Fits q r.next.toNat)
      (rest : Search q r.next.toNat (.scan 0 0 0) next xs value) : Search q n f prev (⟨ls,d⟩::xs) value

def Schedule (q : Request) (xs : List Round) :=
  Search q 0 .initial 0 xs (lastValue q) ∧ xs.length ≤ q.input.length + 1

end Libp2p.CtlExtensions
