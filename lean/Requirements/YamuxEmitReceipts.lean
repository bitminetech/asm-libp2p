import Requirements.YamuxEmitCalls

namespace Libp2p.YamuxEmit

def packed (v : Invocation) (load : Word → Word) (input : Word) :=
  match v.job with
  | .header r => load input = r.header.kind ∧ load (input+8) = r.header.flags ∧
    load (input+16) = v.q.id ∧ load (input+24) = r.header.length
  | .consume _ r => load input = r.heap.offset ∧ load (input+8) = r.limit ∧
    load (input+16) = word r.slot ∧ load (input+24) = word r.shift

def reply (v : Invocation) (load : Word → Word) (byteAt : Word → BitVec 8) :=
  match v.job with
  | .header r => ∀ i : Nat, i < 12 →
    byteAt (v.buffers.args+32+word i) = (Header.bytes v.q r.header)[i]!
  | .consume _ t => load (v.buffers.args+8) = ChunkTake.count t

def updated {M : Type} (w : Writer M) (v : Invocation) (m : M) :=
  let a := v.buffers
  match v.job with
  | .header _ => m
  | .consume r t => w.consume m (a.body r) t

def incoming {M : Type} (w : Writer M) (a : Addresses) (q : Request) (m : M) (e : Edge) :=
  staged w a q m e.cursor e.src.phase


/-- Word addresses written after the payload count is returned in the
second request slot. These must be disjoint from that private slot. -/
def later (base : Word) (t : ChunkTake.Request) (w : Word) :=
  w = ChunkTake.chunk base t+16 ∨ w = ChunkTake.stream base t+104 ∨
  w = ChunkTake.stream base t+88 ∨ w = ChunkTake.stream base t+96 ∨
  ∃ edit ∈ HeapFree.reference t.heap, w = base+word edit.1

def Apart (x y : Word) := ∀ i < 8, ∀ j < 8, x+word i ≠ y+word j

end Libp2p.YamuxEmit
