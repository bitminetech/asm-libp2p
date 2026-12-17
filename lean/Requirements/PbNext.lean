import Reference.PbNext
import Models.VarintGet

namespace Libp2p.PbNext

abbrev Byte := BitVec 8
structure Valid (q : Request) : Prop where
  offset : q.offset < 8
  count : q.offset + q.input.length < 2^64

def source (q : Request) (src : Word) := src + word q.offset
def byteAt (q : Request) (n : Nat) := (q.input[n]?.getD 0).toBitVec

def Inputs (byte : Word → Byte) (load : Word → Word) (src io : Word) (q : Request) :=
  load io = word q.offset ∧ load (io+8) = word q.input.length ∧
  ∀ n, n < q.input.length → byte (source q src + word n) = byteAt q n

def layout {M : Type} (write : M → Word → Word → M) (m : M) (io : Word) (r : Response) :=
  let m := write m io r.found
  let m := write m (io+8) (r.key >>> 3)
  let m := write m (io+16) (r.key &&& 7)
  let m := write m (io+24) r.value
  let m := write m (io+32) r.length
  write m (io+40) r.next

def ResultValid (q : Request) :=
  (reference q).next.toNat ≤ q.input.length ∧
    ((reference q).length ≠ 0 → (reference q).value.toNat + (reference q).length.toNat =
      (reference q).next.toNat)

def Fits (q : Request) (n : Nat) := n ≤ q.input.length
def addByte (x : UInt8) (j : Nat) (a : Word) := a + (x.toBitVec.setWidth 64 <<< (8*j))

inductive Stage where
  | initial
  | scan (key : Word) (index : Nat) (acc : Word)
  | parsed (key acc : Word)
  | fixed (key : Word) (width index : Nat) (acc : Word)
  | report (out : Response)

inductive Block where
  | noInput | enter | short | advance | terminal | tenth | overflow | zero | wireZero | wireBytes | wideShort | wide | narrowShort | narrow | unknown | fixedMore | fixedLast | integer | oversize | slice
  deriving DecidableEq

structure Label where
  block : Block
  pos : Nat

inductive Step (q : Request) (n : Nat) : Stage → Label → Nat → Stage → Prop where
  | noInput (h0 : q.input.length = 0) :
      Step q n .initial ⟨.noInput,n⟩ n (.report empty)
  | enter (h0 : q.input.length ≠ 0) :
      Step q n .initial ⟨.enter,n⟩ n (.scan 0 0 0)
  | short {k : Word} {a : Word} {j : Nat} (h0 : ¬ n < q.input.length) :
      Step q n (.scan k j a) ⟨.short,n⟩ 0 (.report invalid)
  | advance {k : Word} {a : Word} {j : Nat} {x : UInt8} (h0 : n < q.input.length) (h1 : byteAt q n = x.toBitVec) (h2 : j < 9) (h3 : ¬ x.toNat < 128) :
      Step q n (.scan k j a) ⟨.advance,n⟩ (n+1) (.scan k (j+1) (VarintGet.addGroup x j a))
  | terminal {k : Word} {a : Word} {j : Nat} {x : UInt8} (h0 : n < q.input.length) (h1 : byteAt q n = x.toBitVec) (h2 : j < 9) (h3 : x.toNat < 128) :
      Step q n (.scan k j a) ⟨.terminal,n⟩ (n+1) (.parsed k (VarintGet.addGroup x j a))
  | tenth {k : Word} {a : Word} {x : UInt8} (h0 : n < q.input.length) (h1 : byteAt q n = x.toBitVec) (h2 : x = 0) :
      Step q n (.scan k 9 a) ⟨.tenth,n⟩ (n+1) (.parsed k a)
  | overflow {k : Word} {a : Word} {x : UInt8} (h0 : n < q.input.length) (h1 : byteAt q n = x.toBitVec) (h2 : x ≠ 0) :
      Step q n (.scan k 9 a) ⟨.overflow,n⟩ 0 (.report invalid)
  | zero {a : Word} (h0 : a < 8) :
      Step q n (.parsed 0 a) ⟨.zero,n⟩ 0 (.report invalid)
  | wireZero {a : Word} (h0 : ¬ a < 8) (h1 : a &&& 7 = 0) :
      Step q n (.parsed 0 a) ⟨.wireZero,n⟩ n (.scan a 0 0)
  | wireBytes {a : Word} (h0 : ¬ a < 8) (h1 : a &&& 7 ≠ 0) (h2 : a &&& 7 = 2) :
      Step q n (.parsed 0 a) ⟨.wireBytes,n⟩ n (.scan a 0 0)
  | wideShort {a : Word} (h0 : ¬ a < 8) (h1 : a &&& 7 ≠ 0) (h2 : a &&& 7 ≠ 2) (h3 : a &&& 7 = 1) (h4 : word q.input.length - word n < 8) :
      Step q n (.parsed 0 a) ⟨.wideShort,n⟩ 0 (.report invalid)
  | wide {a : Word} (h0 : ¬ a < 8) (h1 : a &&& 7 ≠ 0) (h2 : a &&& 7 ≠ 2) (h3 : a &&& 7 = 1) (h4 : ¬ word q.input.length - word n < 8) :
      Step q n (.parsed 0 a) ⟨.wide,n⟩ n (.fixed a 8 0 0)
  | narrowShort {a : Word} (h0 : ¬ a < 8) (h1 : a &&& 7 ≠ 0) (h2 : a &&& 7 ≠ 2) (h3 : a &&& 7 ≠ 1) (h4 : a &&& 7 = 5) (h5 : word q.input.length - word n < 4) :
      Step q n (.parsed 0 a) ⟨.narrowShort,n⟩ 0 (.report invalid)
  | narrow {a : Word} (h0 : ¬ a < 8) (h1 : a &&& 7 ≠ 0) (h2 : a &&& 7 ≠ 2) (h3 : a &&& 7 ≠ 1) (h4 : a &&& 7 = 5) (h5 : ¬ word q.input.length - word n < 4) :
      Step q n (.parsed 0 a) ⟨.narrow,n⟩ n (.fixed a 4 0 0)
  | unknown {a : Word} (h0 : ¬ a < 8) (h1 : a &&& 7 ≠ 0) (h2 : a &&& 7 ≠ 2) (h3 : a &&& 7 ≠ 1) (h4 : a &&& 7 ≠ 5) :
      Step q n (.parsed 0 a) ⟨.unknown,n⟩ 0 (.report invalid)
  | fixedMore {k : Word} {a : Word} {j : Nat} {w : Nat} {x : UInt8} (h0 : n < q.input.length) (h1 : byteAt q n = x.toBitVec) (h2 : j < 8) (h3 : w ≤ 8) (h4 : j+1 ≠ w) :
      Step q n (.fixed k w j a) ⟨.fixedMore,n⟩ (n+1) (.fixed k w (j+1) (addByte x j a))
  | fixedLast {k : Word} {a : Word} {j : Nat} {w : Nat} {x : UInt8} (h0 : n < q.input.length) (h1 : byteAt q n = x.toBitVec) (h2 : j < 8) (h3 : j+1 = w) :
      Step q n (.fixed k w j a) ⟨.fixedLast,n⟩ (n+1) (.report (scalarResult k (addByte x j a) (n+1)))
  | integer {k : Word} {a : Word} (h0 : k ≠ 0) (h1 : k &&& 7 = 0) :
      Step q n (.parsed k a) ⟨.integer,n⟩ n (.report (scalarResult k a n))
  | oversize {k : Word} {a : Word} (h0 : k ≠ 0) (h1 : k &&& 7 ≠ 0) (h2 : word q.input.length - word n < a) :
      Step q n (.parsed k a) ⟨.oversize,n⟩ 0 (.report invalid)
  | slice {k : Word} {a : Word} (h0 : k ≠ 0) (h1 : k &&& 7 ≠ 0) (h2 : ¬ word q.input.length - word n < a) :
      Step q n (.parsed k a) ⟨.slice,n⟩ n (.report ⟨1,k,word n,a,word n+a⟩)

inductive Path (q : Request) : Nat → Stage → List Label → Nat → Stage → Prop
  | stop {n a} : Path q n a [] n a
  | next {n a l j b xs k d} (first : Step q n a l j b)
      (tail : Path q j b xs k d) : Path q n a (l :: xs) k d

def Schedule (q : Request) (xs : List Label) :=
  (∃ n, Path q 0 .initial xs n (.report (reference q))) ∧ xs.length ≤ 23

end Libp2p.PbNext
