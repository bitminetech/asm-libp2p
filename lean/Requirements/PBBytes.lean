import Reference.PBBytes
namespace Libp2p.PBBytes

structure Valid (q : Request) : Prop where
  src : q.src < 8
  dst : q.dst < 8
  length : q.total < 2^64
def Fields (read : Word → Word) (r : Word) (q : Request) :=
  read r = q.field.toBitVec ∧ read (r+8) = q.value ∧ read (r+16) = word q.src ∧ read (r+24) = word q.dst
def Contents (read : Word → Byte) (a : Word) (xs : List Byte) :=
  ∀ i (h : i < xs.length), read (address a i) = xs[i]
def Public (q r : Request) :=
  q.field = r.field ∧ q.count = r.count ∧ q.src = r.src ∧ q.dst = r.dst

def varTrace {α : Type} (more last : Word → List α) (a : Word) : Nat → List α
  | 0 => last a
  | n+1 => more a ++ varTrace more last (a+1) n
def payloadTrace {α : Type} (step : Word → Word → List α) (src dst : Word) : Nat → List α
  | 0 => []
  | n+1 => step src dst ++ payloadTrace step (src+1) (dst+1) n

end Libp2p.PBBytes
