import Reference.FreeKept
import Requirements.HeapFree

namespace Libp2p.FreeKept

structure Member (q : Request) (h : Node) : Prop where
  valid : HeapFree.Valid h
  start : h.start = q.heap.start
  top : h.top = q.heap.top
  allocated : ∃ b, h.block = some b

structure Valid (q : Request) : Prop where
  heap : HeapFree.Valid q.heap
  lower : 1992 ≤ q.heap.start
  members : ∀ h ∈ q.nodes, Member q h
  unique : (q.nodes.map HeapFree.Request.offset).Nodup
  capacity : q.nodes.length * 64 ≤ q.heap.capacity

abbrev View := Nat → Word

def update (v : View) (e : HeapFree.Edit) : View :=
  fun i => if i = e.1 then e.2 else v i

/-- The logical list describes the live links and allocator metadata in a
single input buffer. Subsequent heap snapshots are interpreted after the
abstract allocator's edits, independently of any ISA or scratch memory. -/
def Ready : List Node → View → Prop
  | [], _ => True
  | h::xs, v =>
    v (nextIndex h) = head xs ∧
    (∀ e ∈ HeapFree.inputFields h, v e.1 = e.2) ∧
    Ready xs ((HeapFree.reference h).foldl update (update v (kept,head xs)))

def Inputs (load : Word → Word) (p : Word) (q : Request) :=
  load (p+word kept) = head q.nodes ∧ Ready q.nodes (fun i => load (p+word i))

def Outcome (q : Request) :=
  (q.nodes.map HeapFree.Request.offset).Nodup ∧
  (∀ h ∈ q.nodes, h.offset ≠ 0 ∧ HeapFree.Outcome h) ∧ q.nodes.length ≤ 2^34

end Libp2p.FreeKept
