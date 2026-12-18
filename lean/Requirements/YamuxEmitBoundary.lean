import Requirements.YamuxEmitReceipts

namespace Libp2p.YamuxEmit

def context (b stack : Word) (a : Addresses) (q : Request) (e : Edge) (back : Op → Word)
    (job : Job) : Invocation := ⟨b,back e.op,stack,a,q,job⟩

structure Inputs (load : Word → Word) (a : Addresses) (q : Request) (s : Cursor) : Prop where
  conn : load a.input = word q.conn
  slot : load (a.input+8) = word q.slot
  skip : load (a.input+16) = q.skip
  capacity : load (a.input+24) = q.capacity
  flags : load (a.stream q+24) = s.flags
  id : load (a.stream q+16) = q.id
  fields : Metadata load a q s

/-- The public queue description is a consistent view of the initialized
storage, including the heap state exposed by each logical removal. -/
structure View {M : Type} (w : Writer M) (load : M → Word → Word) (a : Addresses)
    (q : Request) (s : Cursor) (m : M) : Prop where
  original : Inputs (load m) a q s
  cursors : ∀ rs spot, Prefix q s rs spot → BeforeFinish spot.phase →
    Metadata (load (memory w a q m rs spot)) a q spot.cursor
  pending : ∀ rs s' h rest, Prefix q s rs ⟨.writeRet h rest,s'⟩ →
    load (memory w a q m rs ⟨.writeRet h rest,s'⟩) (a.stream q+64) = s'.credit

def span (q : Request) := q.skip.toNat + q.capacity.toNat

def Fits (q : Request) (x : Nat) := x % 8 = 0 ∧ x+8 ≤ q.extent

end Libp2p.YamuxEmit
