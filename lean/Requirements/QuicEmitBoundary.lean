import Requirements.QuicEmitReceipts

namespace Libp2p.QuicEmit

def context (b stack : Word) (a : Addresses) (q : Request) (e : Edge) (back : Op → Word)
    (job : Job) : Invocation := ⟨b,back e.op,stack,a,q,job⟩

structure Inputs (load : Word → Word) (a : Addresses) (q : Request) (s : Cursor) : Prop where
  conn : load a.input = q.conn
  slot : load (a.input+8) = word q.slot
  flags : load (a.stream q+24) = s.flags
  wire : load (a.stream q+16) = q.wire
  generation : (load (a.stream q)).setWidth 32 = q.generation
  streams : load (a.state+1312) = word q.pick.table.start
  header : load (a.events q) = s.header.size ∧ load (a.events q+8) = s.header.offset ∧
    load (a.events q+16) = s.header.count
  fields : Metadata load a q s

/-- The public queue description is a consistent view of the initialized
storage, including the heap state exposed by each logical removal. -/
structure View {M : Type} (w : Writer M) (load : M → Word → Word) (a : Addresses)
    (q : Request) (s : Cursor) (m : M) : Prop where
  original : Inputs (load m) a q s
  cursors : ∀ rs spot, Prefix q s rs spot → BeforeFinish spot.phase →
    Metadata (load (memory w a q m rs spot)) a q spot.cursor
  pending : ∀ rs s' h rest, Prefix q s rs ⟨.takeRet h rest,s'⟩ →
    load (memory w a q m rs ⟨.takeRet h rest,s'⟩) (a.stream q+360) = s'.flight

def Fits (q : Request) (x : Nat) := x % 8 = 0 ∧ x+8 ≤ q.extent

end Libp2p.QuicEmit
