import Init.Data.BitVec
import Init.Omega

namespace Libp2p.StreamAppend

abbrev Word := BitVec 64

def noneOffset : Word := -1
def stateHeader : Nat := 2008
def streamTableOffset : Nat := 1312
def streamCountOffset : Nat := 1320
def heapOffset : Nat := 1464
def heapSizeOffset : Nat := 1472
def streamSize : Nat := 368
def headOffset : Nat := 88
def tailOffset : Nat := 96
def bytesOffset : Nat := 104
def headerSize : Nat := 16
def nextOffset : Nat := 0
def lengthOffset : Nat := 8
def doneOffset : Nat := 16
def dataOffset : Nat := 24

def address (base : Word) (offset : Nat) : Word := base + BitVec.ofNat 64 offset

structure Chunk where
  offset : Word
  order : Nat
  length : Nat
  sent : Nat
  deriving DecidableEq

def Chunk.capacity (chunk : Chunk) : Nat := 2 ^ chunk.order - headerSize

def Chunk.live (chunk : Chunk) (extent : Nat) : Prop :=
  6 ≤ chunk.order ∧ chunk.order ≤ 47 ∧
  headerSize ≤ chunk.offset.toNat ∧ chunk.offset.toNat % 8 = 0 ∧
  chunk.offset.toNat + chunk.capacity ≤ extent ∧
  dataOffset + chunk.length ≤ chunk.capacity ∧ chunk.sent ≤ chunk.length

def Chunk.block (chunk : Chunk) : Nat × Nat :=
  (chunk.offset.toNat - headerSize, chunk.offset.toNat + chunk.capacity)

def apart (first second : Nat × Nat) : Prop :=
  first.2 ≤ second.1 ∨ second.2 ≤ first.1

def pending (queue : List Chunk) : Nat :=
  (queue.map fun chunk => chunk.length - chunk.sent).sum

def first (queue : List Chunk) : Word :=
  (queue.head?.map Chunk.offset).getD noneOffset

def last (queue : List Chunk) : Word :=
  (queue.getLast?.map Chunk.offset).getD noneOffset

def links (base : Word) (read : Word → Word) : List Chunk → Prop
  | [] => True
  | chunk :: rest =>
      read (address (base + chunk.offset) nextOffset) = first rest ∧ links base read rest

structure Input where
  state : Word
  query : Word
  extent : Nat
  stream : Word
  queue : List Chunk
  incoming : Chunk
  read : Word → Word

def Input.slot (i : Input) : Word := i.state + i.stream

structure Input.Valid (i : Input) : Prop where
  aligned : i.state.toNat % 8 = 0 ∧ i.query.toNat % 8 = 0 ∧ i.stream.toNat % 8 = 0
  bounded : i.state.toNat + i.extent ≤ 2^64 ∧ i.query.toNat + 16 ≤ 2^64
  stateSize : i.read i.state = BitVec.ofNat 64 i.extent
  slot : ∃ index, index < (i.read (address i.state streamCountOffset)).toNat ∧
    i.stream.toNat = (i.read (address i.state streamTableOffset)).toNat + index * streamSize ∧
    stateHeader ≤ i.stream.toNat ∧ i.stream.toNat + streamSize ≤ i.extent
  used : (i.read i.slot).extractLsb' 32 32 = 1
  heap : ∀ chunk ∈ i.queue ++ [i.incoming],
    let start := (i.read (address i.state heapOffset)).toNat
    let extent := (i.read (address i.state heapSizeOffset)).toNat
    start ≤ chunk.block.1 ∧ chunk.block.2 ≤ start + extent ∧
    (chunk.block.1 - start) % (2 ^ chunk.order) = 0 ∧
    i.read (address i.state chunk.block.1) = BitVec.ofNat 64 chunk.order
  query : i.read i.query = i.stream ∧ i.read (address i.query 8) = i.incoming.offset
  live : ∀ chunk ∈ i.queue ++ [i.incoming], chunk.live i.extent
  blocks : (i.queue ++ [i.incoming]).Pairwise (fun x y => apart x.block y.block)
  slotApart : ∀ chunk ∈ i.queue ++ [i.incoming],
    apart (i.stream.toNat, i.stream.toNat + streamSize) chunk.block
  link : links i.state i.read i.queue
  lengths : ∀ chunk ∈ i.queue ++ [i.incoming],
    i.read (address (i.state + chunk.offset) lengthOffset) = BitVec.ofNat 64 chunk.length ∧
    i.read (address (i.state + chunk.offset) doneOffset) = BitVec.ofNat 64 chunk.sent
  detached : i.read (address (i.state + i.incoming.offset) nextOffset) = noneOffset ∧ i.incoming.sent = 0
  head : i.read (address i.slot headOffset) = first i.queue
  tail : i.read (address i.slot tailOffset) = last i.queue
  bytes : i.read (address i.slot bytesOffset) = BitVec.ofNat 64 (pending i.queue)
  byteBound : pending i.queue + i.incoming.length < 2^64

def reference (i : Input) : List Chunk := i.queue ++ [i.incoming]

def updatedLink (i : Input) : Word :=
  match i.queue.getLast? with
  | none => address i.slot headOffset
  | some tail => address (i.state + tail.offset) nextOffset

def writes (i : Input) : List (Word × Word) :=
  [(updatedLink i, i.incoming.offset),
   (address i.slot tailOffset, i.incoming.offset),
   (address i.slot bytesOffset, BitVec.ofNat 64 (pending (reference i)))]

theorem pendingAppend (i : Input) (v : i.Valid) :
    pending (reference i) = pending i.queue + i.incoming.length := by
  simp [pending, reference, v.detached.2]

theorem lastAppend (i : Input) : last (reference i) = i.incoming.offset := by
  simp [last, reference]

theorem membership (i : Input) (c : Chunk) :
    c ∈ reference i ↔ c ∈ i.queue ∨ c = i.incoming := by
  simp [reference]

theorem preservesOwnership (i : Input) (v : i.Valid) :
    (reference i).Pairwise (fun x y => apart x.block y.block) ∧
      (∀ c ∈ reference i, c.live i.extent) := ⟨v.blocks, v.live⟩

end Libp2p.StreamAppend
