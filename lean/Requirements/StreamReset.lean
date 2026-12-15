import Reference.StreamReset
import Requirements.HeapFree

namespace Libp2p.StreamReset

structure Member (q : Request) (h : Node) : Prop where
  valid : HeapFree.Valid h
  start : h.start = q.heap.start
  top : h.top = q.heap.top
  allocated : ∃ b, h.block = some b

structure Valid (q : Request) : Prop where
  heap : HeapFree.Valid q.heap
  lower : 1992 ≤ q.slot
  aligned : q.slot % 8 = 0
  limit : q.slot + 368 ≤ q.heap.start
  members : ∀ h ∈ q.nodes, Member q h
  unique : (q.nodes.map HeapFree.Request.offset).Nodup
  capacity : q.nodes.length * 64 ≤ q.heap.capacity

abbrev View := Nat → Word

def update (v : View) (e : HeapFree.Edit) : View :=
  fun i => if i = e.1 then e.2 else v i

/-- The logical list describes the live links and allocator metadata in a
single input buffer. Subsequent heap snapshots are interpreted after the
abstract allocator's edits, independently of any ISA or scratch memory. -/
def Ready (q : Request) : List Node → View → Prop
  | [], _ => True
  | h::xs, v =>
    v (nextIndex h) = head xs ∧
    (∀ e ∈ HeapFree.inputFields h, v e.1 = e.2) ∧
    Ready q xs ((HeapFree.reference h).foldl update (update v (front q,head xs)))

def Inputs (load : Word → Word) (p a : Word) (q : Request) :=
  load a = word q.slot ∧ load (record p q+24) = q.flags ∧
    load (record p q+88) = head q.nodes ∧ Ready q q.nodes (fun i => load (p+word i))

def Outcome (q : Request) :=
  (q.nodes.map HeapFree.Request.offset).Nodup ∧
  (∀ h ∈ q.nodes, h.offset ≠ -1 ∧ HeapFree.Outcome h) ∧ q.nodes.length ≤ 2^34 ∧
  (resetFlags q.flags &&& 32) = 32 ∧ (resetFlags q.flags &&& 128) = 0

end Libp2p.StreamReset
