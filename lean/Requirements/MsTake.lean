import Reference.MsTake
import Models.VarintGet

namespace Libp2p.MsTake

structure Valid (q : Request) : Prop where
  capacity : q.capacity = 136 ∨ q.capacity = 160
  held : q.held.length ≤ q.capacity
  offset : q.offset < 8
  count : q.offset + q.incoming.length < 2^64

abbrev Byte := BitVec 8
def source (q : Request) (src : Word) := src + word q.offset
def buffer (ms : Word) := ms + 24
def size (q : Request) (n : Nat) := q.held.length + n
def prefixBytes (q : Request) (n : Nat) := q.held ++ q.incoming.take n
def byteAt (xs : List UInt8) (i : Nat) := (xs[i]?.getD 0).toBitVec

def Inputs (byte : Word → Byte) (load : Word → Word) (ms src io : Word) (q : Request) :=
  load (ms+8) = word q.held.length ∧ load io = word q.capacity ∧
  load (io+8) = word q.offset ∧ load (io+16) = word q.incoming.length ∧
  (∀ i, i < q.held.length → byte (buffer ms + word i) = byteAt q.held i) ∧
  (∀ i, i < q.incoming.length → byte (source q src + word i) = byteAt q.incoming i)

/-- The receiver publishes the new byte count after each copied byte. -/
def fill {M : Type} (put : M → Word → Byte → M) (write : M → Word → Word → M)
    (m : M) (ms : Word) (q : Request) : Nat → M
  | 0 => m
  | n+1 => write (put (fill put write m ms q n)
      (buffer ms + word (size q n)) (byteAt q.incoming n)) (ms+8) (word (size q (n+1)))

def finish {M : Type} (write : M → Word → Word → M) (m : M) (ms : Word) : Option Nat → M
  | none => m
  | some width => write m (ms+16) (word width)

def layout {M : Type} (put : M → Word → Byte → M) (write : M → Word → Word → M)
    (m : M) (ms io : Word) (q : Request) (r : Response) :=
  let data := finish write (fill put write m ms q r.taken) ms r.width
  write (write data (io+24) (word r.taken)) (io+32) r.outcome.code

def ResultValid (q : Request) :=
  (reference q).taken ≤ q.incoming.length ∧ (reference q).held.length ≤ q.capacity ∧
    (reference q).held = prefixBytes q (reference q).taken

inductive Stage where
  | outer
  | scan (i : Nat) (acc : Word)
  | check (width : Nat) (len : Word)
  | report (width : Option Nat) (outcome : Outcome)

inductive Block where
  | empty | full | push | short | advance | terminal | tenth | incomplete | badTenth | overflow
  | zero | tooLong | waitMore | newline | wrongEnd
  deriving DecidableEq

structure Label where
  block : Block
  taken : Nat
  index : Nat := 0

def Fits (q : Request) (n : Nat) := n ≤ q.incoming.length ∧ size q n ≤ q.capacity

/-- A path through the reader. Labels expose the public branch and address
indices. A scalar scan uses at most nine payload groups and a final byte. -/
inductive Step (q : Request) (n : Nat) : Stage → Label → Nat → Stage → Prop
  | empty (endOfInput : ¬ n < q.incoming.length) :
      Step q n .outer ⟨.empty,n,0⟩ n (.report none .partialFrame)
  | full (more : n < q.incoming.length) (noRoom : ¬ size q n < q.capacity) :
      Step q n .outer ⟨.full,n,0⟩ n (.report none .invalid)
  | push (more : n < q.incoming.length) (room : size q n < q.capacity) :
      Step q n .outer ⟨.push,n,0⟩ (n+1) (.scan 0 0)
  | short {i a} (bound : i ≤ 9) (endOfBuffer : ¬ i < size q n) :
      Step q n (.scan i a) ⟨.short,n,i⟩ n .outer
  | advance {i a} {b : UInt8} (early : i < 9) (inside : i < size q n)
      (byte : byteAt (prefixBytes q n) i = b.toBitVec) (high : ¬ b.toNat < 128) :
      Step q n (.scan i a) ⟨.advance,n,i⟩ n (.scan (i+1) (VarintGet.addGroup b i a))
  | terminal {i a} {b : UInt8} (early : i < 9) (inside : i < size q n)
      (byte : byteAt (prefixBytes q n) i = b.toBitVec) (low : b.toNat < 128) :
      Step q n (.scan i a) ⟨.terminal,n,i⟩ n (.check (i+1) (VarintGet.addGroup b i a))
  | tenth {a} (inside : 9 < size q n) (byte : byteAt (prefixBytes q n) 9 = 0) :
      Step q n (.scan 9 a) ⟨.tenth,n,9⟩ n (.check 10 a)
  | incomplete {a} (ten : size q n = 10)
      (byte : byteAt (prefixBytes q n) 9 = 128 ∨ byteAt (prefixBytes q n) 9 = 129) :
      Step q n (.scan 9 a) ⟨.incomplete,n,9⟩ n .outer
  | badTenth {a} (inside : 9 < size q n) (nonzero : byteAt (prefixBytes q n) 9 ≠ 0)
      (byte : byteAt (prefixBytes q n) 9 &&& 254 ≠ 128) :
      Step q n (.scan 9 a) ⟨.badTenth,n,9⟩ n (.report none .invalid)
  | overflow {a} (extra : 10 < size q n)
      (byte : byteAt (prefixBytes q n) 9 = 128 ∨ byteAt (prefixBytes q n) 9 = 129) :
      Step q n (.scan 9 a) ⟨.overflow,n,9⟩ n (.report none .invalid)
  | zero {i} : Step q n (.check i 0) ⟨.zero,n,0⟩ n (.report none .invalid)
  | tooLong {i len} (nonzero : len ≠ 0) (long : word q.capacity - word i < len) :
      Step q n (.check i len) ⟨.tooLong,n,0⟩ n (.report none .invalid)
  | waitMore {i len} (nonzero : len ≠ 0) (room : ¬ word q.capacity - word i < len)
      (short : word (size q n) < len + word i) :
      Step q n (.check i len) ⟨.waitMore,n,0⟩ n .outer
  | newline {i len} (nonzero : len ≠ 0) (room : ¬ word q.capacity - word i < len)
      (done : ¬ word (size q n) < len + word i) (pos : 0 < size q n)
      (last : byteAt (prefixBytes q n) (size q n-1) = 10) :
      Step q n (.check i len) ⟨.newline,n,0⟩ n (.report (some i) .complete)
  | wrongEnd {i len} (nonzero : len ≠ 0) (room : ¬ word q.capacity - word i < len)
      (done : ¬ word (size q n) < len + word i) (pos : 0 < size q n)
      (last : byteAt (prefixBytes q n) (size q n-1) ≠ 10) :
      Step q n (.check i len) ⟨.wrongEnd,n,0⟩ n (.report (some i) .invalid)

inductive Path (q : Request) : Nat → Stage → List Label → Nat → Stage → Prop
  | stop {n a} : Path q n a [] n a
  | next {n a l j b xs k d} (first : Step q n a l j b)
      (tail : Path q j b xs k d) : Path q n a (l :: xs) k d

def Schedule (q : Request) (xs : List Label) :=
  Path q 0 .outer xs (reference q).taken (.report (reference q).width (reference q).outcome) ∧
  xs.length ≤ 12*q.incoming.length + 1

end Libp2p.MsTake
