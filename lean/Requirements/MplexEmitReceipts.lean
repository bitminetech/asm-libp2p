import Requirements.MplexEmitCalls

namespace Libp2p.MplexEmit

def packed (v : Invocation) (load : Word → Word) (input : Word) :=
  match v.job with
  | .header r => load input = key v.q r.header ∧ load (input+8) = r.header.length
  | .consume _ r => load input = r.heap.offset ∧ load (input+8) = r.limit ∧
    load (input+16) = word r.slot ∧ load (input+24) = word r.shift

def bytes (v : Word) := (VarintPut.reference (UInt64.ofBitVec v)).map UInt8.toBitVec

def RecordOK (load : Word → Word) (byteAt : Word → BitVec 8) (p v : Word) :=
  load p = word (bytes v).length ∧
  ∀ i < (bytes v).length, byteAt (p+8+word i) = (bytes v)[i]!

def reply (v : Invocation) (load : Word → Word) (byteAt : Word → BitVec 8) :=
  match v.job with
  | .header r => RecordOK load byteAt (v.buffers.args+16) (key v.q r.header) ∧
    RecordOK load byteAt (v.buffers.args+40) r.header.length
  | .consume _ t => load (v.buffers.args+8) = ChunkTake.count t

def updated {M : Type} (w : Writer M) (v : Invocation) (m : M) :=
  let a := v.buffers
  match v.job with
  | .header _ => m
  | .consume r t => w.consume m ((a.output+r) &&& (-8)) t

def incoming {M : Type} (w : Writer M) (a : Addresses) (q : Request) (m : M) (e : Edge) :=
  staged w a q m e.cursor e.src.phase


/-- Word addresses written after the payload count is returned in the
second request slot. These must be disjoint from that private slot. -/
def later (base : Word) (t : ChunkTake.Request) (w : Word) :=
  w = ChunkTake.chunk base t+16 ∨ w = ChunkTake.stream base t+104 ∨
  w = ChunkTake.stream base t+88 ∨ w = ChunkTake.stream base t+96 ∨
  ∃ edit ∈ HeapFree.reference t.heap, w = base+word edit.1

def Apart (x y : Word) := ∀ i < 8, ∀ j < 8, x+word i ≠ y+word j

end Libp2p.MplexEmit
